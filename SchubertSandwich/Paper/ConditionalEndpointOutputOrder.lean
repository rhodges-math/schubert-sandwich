import SchubertSandwich.Paper.ConditionalDecoder.EndpointCoefficientAddress
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # Locating an unpadded polynomial index in the elimination output -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- The leading bit of a padded slot says whether that slot contains a polynomial. -/
def endpointAtomPresenceAddress (factor width row column : ℕ) : ℕ :=
  row * qeOutputClauseStride factor width + (1 + column * qeOutputAtomStride factor width)

/-- The presence address uses only a fixed number of compact arithmetic operations. -/
theorem endpointAtomPresenceAddress_directory {F W C A : List Bool → ℕ}
    (hf : DirectoryNat F) (hw : DirectoryNat W) (hc : DirectoryNat C) (ha : DirectoryNat A) :
    DirectoryNat (fun x => endpointAtomPresenceAddress (F x) (W x) (C x) (A x)) := by
  let one := DirectoryNat.constant 1
  let atom := one.add ((DirectoryNat.constant 3).add
    ((hf.add one).mul (((hw.add one).mul hf).add one)))
  let clause := one.add (hf.mul atom)
  exact (hc.mul clause).add (one.add (ha.mul atom))

/-- The padded tag reads true exactly at a present atom. -/
theorem endpointAtomPresenceAddress_read (output : RealQEOutput) {factor width : ℕ}
    (c a : Fin factor) :
    (output.outputWord factor width)[endpointAtomPresenceAddress factor width c.val a.val]? =
      some ((output[c.val]?.bind (fun row => row[a.val]?)).isSome) := by
  have h := output.outputWord_atomSlot factor width c a (offset := 0)
    (by unfold qeOutputAtomStride; omega)
  rw [Nat.add_zero] at h
  rw [endpointAtomPresenceAddress, h]
  cases (output[c.val]?.bind (fun row => row[a.val]?)) <;> rfl

private theorem readPaddedList {α : Type*} (n : ℕ) (xs : List α) :
    (List.ofFn fun i : Fin n => xs[i.val]?).filterMap id = xs.take n := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp [List.ofFn_succ]
    | cons x xs =>
      simp [List.ofFn_succ]
      exact ih xs

private def taggedOutput (output : RealQEOutput) (factor : ℕ) :
    List ((Fin factor × Fin factor) × UnivariateSignAtom) :=
  (List.ofFn fun c : Fin factor => (List.finRange factor).filterMap fun a =>
    (output[c.val]?.bind (fun row => row[a.val]?)).map (fun atom => ((c, a), atom))).flatten

private theorem paddedRows {α : Type*} (factor : ℕ) (rows : List (List α))
    (bound : rows.length ≤ factor) :
    (List.ofFn fun c : Fin factor => rows[c.val]?.getD []).flatten = rows.flatten := by
  induction factor generalizing rows with
  | zero =>
    have nil : rows = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    simp [nil]
  | succ factor ih =>
    cases rows with
    | nil => simp
    | cons row rows =>
      simp only [List.ofFn_succ, List.flatten_cons, Fin.val_zero, List.getElem?_cons_zero,
        Option.getD_some, Fin.val_succ, List.getElem?_cons_succ]
      rw [ih rows (Nat.le_of_succ_le_succ bound)]

private theorem taggedOutput_atoms (output : RealQEOutput) {factor width : ℕ}
    (bound : RenegarOutputBounds output factor width) :
    (taggedOutput output factor).map Prod.snd = output.flatten := by
  unfold taggedOutput
  simp only [List.map_flatten, List.map_ofFn, List.map_filterMap, Option.map_map,
    Function.comp_def]
  have h (c : Fin factor) :
      (List.finRange factor).filterMap (fun a => output[c.val]?.bind (fun row => row[a.val]?)) =
        output[c.val]?.getD [] := by
    by_cases hc : c.val < output.length
    · have sub := List.sublist_flatten_of_mem (List.getElem_mem (l := output) hc)
      have width : output[c.val].length ≤ factor := sub.length_le.trans bound.2.1
      rw [List.getElem?_eq_getElem hc, Option.getD_some]
      change (List.finRange factor).filterMap (fun a => (output[c.val])[a.val]?) = _
      simpa only [List.ofFn_eq_map, List.filterMap_map, Function.comp_apply, id_eq,
        List.take_of_length_le width] using readPaddedList factor output[c.val]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hc), Option.getD_none]
      simp
  rw [← paddedRows factor output bound.1]
  congr 1
  apply congrArg List.ofFn
  funext c
  change (List.finRange factor).filterMap (fun a => (output[c.val]?.bind
    (fun row => row[a.val]?)).map id) = _
  simpa only [Option.map_id, id_eq] using h c

/-- Read the padded presence bits in row-major order, counting only the present slots. -/
def endpointOutputLocation (factor width : ℕ) (read : ℕ → Bool) (index : ℕ) :
    Option (Fin factor × Fin factor) :=
  ((List.ofFn fun c : Fin factor => (List.finRange factor).filterMap fun a =>
    if read (endpointAtomPresenceAddress factor width c.val a.val) then some (c, a)
    else none).flatten)[index]?

private theorem taggedOutput_locations (output : RealQEOutput) (factor width : ℕ) :
    (taggedOutput output factor).map Prod.fst =
      (List.ofFn fun c : Fin factor => (List.finRange factor).filterMap fun a =>
        if (output.outputWord factor width)[endpointAtomPresenceAddress factor width
            c.val a.val]?.getD false then some (c, a) else none).flatten := by
  unfold taggedOutput
  simp only [List.map_flatten, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext c
  simp only [Function.comp_apply, List.map_filterMap, Option.map_map]
  apply List.filterMap_congr
  intro a _
  rw [endpointAtomPresenceAddress_read output c a, Option.getD_some]
  cases (output[c.val]?.bind (fun row => row[a.val]?)) <;> rfl

/-- Running the presence scan gives the slot of exactly the polynomial selected by the
unpadded list order, even when some clauses are empty. -/
theorem endpointOutputLocation_read (output : RealQEOutput) {factor width : ℕ}
    (bound : RenegarOutputBounds output factor width) (i : Fin output.flatten.length) :
    ∃ c a : Fin factor,
      endpointOutputLocation factor width (fun j => (output.outputWord factor width)[j]?.getD
        false) i.val = some (c, a) ∧
      output[c.val]?.bind (fun row => row[a.val]?) = some (output.flatten.get i) := by
  let outputSlots := taggedOutput output factor
  have atoms : outputSlots.map Prod.snd = output.flatten := taggedOutput_atoms output bound
  have length : outputSlots.length = output.flatten.length :=
    (List.length_map _).symm.trans (congrArg List.length atoms)
  have fit : i.val < outputSlots.length := length.symm ▸ i.isLt
  let slot := outputSlots[i.val]
  have hslot : slot ∈ outputSlots := List.getElem_mem fit
  obtain ⟨row, hr, hin⟩ := List.mem_flatten.mp hslot
  obtain ⟨c, hc⟩ := List.mem_ofFn.mp hr
  rw [← hc] at hin
  obtain ⟨a, _, pairAtom⟩ := List.mem_filterMap.mp hin
  let found := output[c.val]?.bind (fun row => row[a.val]?)
  change found.map (fun atom => ((c, a), atom)) = some slot at pairAtom
  obtain ⟨atom, ha⟩ : ∃ atom, found = some atom := by
    cases h : found with
    | none => simp [h] at pairAtom
    | some atom => exact ⟨atom, rfl⟩
  rw [ha, Option.map_some, Option.some.injEq] at pairAtom
  refine ⟨c, a, ?_, ?_⟩
  · unfold endpointOutputLocation
    rw [← taggedOutput_locations, ← show outputSlots = taggedOutput output factor from rfl,
      List.getElem?_map, List.getElem?_eq_getElem fit, Option.map_some]
    exact congrArg (fun v => some v.1) pairAtom.symm
  · have h := congrArg (fun l : List UnivariateSignAtom => l[i.val]?) atoms
    change (outputSlots.map Prod.snd)[i.val]? = output.flatten[i.val]? at h
    rw [List.getElem?_map, List.getElem?_eq_getElem fit, List.getElem?_eq_getElem i.isLt,
      Option.map_some] at h
    exact ha.trans ((congrArg (fun v => some v.2) pairAtom).trans h)

/-- A present padded slot gives selected clause and atom indices with the same values. -/
theorem endpointOutputSlot_indices (output : RealQEOutput) (row column : ℕ)
    (atom : UnivariateSignAtom) (someAtom : output[row]?.bind (fun r => r[column]?) = some atom) :
    ∃ (c : Fin output.length) (a : Fin (output.get c).length),
      c.val = row ∧ a.val = column ∧ (output.get c).get a = atom := by
  cases h : output[row]? with
  | none => rw [h, Option.bind_none] at someAtom; cases someAtom
  | some clause =>
    obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rw [h, Option.bind_some] at someAtom
    obtain ⟨ha, equal⟩ := List.getElem?_eq_some_iff.mp someAtom
    exact ⟨⟨row, hc⟩, ⟨column, ha⟩, rfl, rfl, equal⟩

end Sandwich
