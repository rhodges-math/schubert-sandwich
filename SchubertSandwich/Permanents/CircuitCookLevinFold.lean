import SchubertSandwich.Permanents.CircuitCookLevinAppend

/-! # Folding Boolean gates

A disjunction uses one gate per added wire. The same construction with
complemented wire signs computes a conjunction.
-/

namespace Permanents

open Complexity.SAT

/-- Complement the value carried by a signed circuit wire. -/
def circuitComplement (wire : Lit) : Lit :=
  ⟨!wire.sign, wire.var⟩

/-- Complementing the sign complements the evaluation. -/
theorem circuitComplement_eval (a : Assignment) (wire : Lit) :
    (circuitComplement wire).eval a = !wire.eval a := by
  change (a.get wire.var == !wire.sign) = !(a.get wire.var == wire.sign)
  cases a.get wire.var <;> cases wire.sign <;> rfl

/-- Append a disjunction from an initial wire and a list of other existing wires. -/
def circuitOr (width : ℕ) (initial : Lit) : List Lit → List CircuitGate × Lit
  | [] => ([], initial)
  | wire :: rest =>
      let suffix := circuitOr (width + 1) ⟨true, width⟩ rest
      (.or initial wire :: suffix.1, suffix.2)

/-- The disjunction adds one gate per additional wire. -/
theorem circuitOr_length (width : ℕ) (initial : Lit) (wires : List Lit) :
    (circuitOr width initial wires).1.length = wires.length := by
  induction wires generalizing width initial with
  | nil => rfl
  | cons wire rest ih => simp only [circuitOr, List.length_cons, ih]

/-- Every instruction and the final output of the disjunction have in-range indices. -/
theorem circuitOr_ordered {width : ℕ} {initial : Lit} {wires : List Lit}
    (hi : initial.var < width) (hw : ∀ wire ∈ wires, wire.var < width) :
    circuitGatesInOrder width (circuitOr width initial wires).1 ∧
      (circuitOr width initial wires).2.var < width + wires.length := by
  induction wires generalizing width initial with
  | nil =>
      exact ⟨trivial, by simpa only [circuitOr, List.length_nil, Nat.add_zero] using hi⟩
  | cons wire rest ih =>
      have hrest : ∀ w ∈ rest, w.var < width + 1 := fun w hm =>
        (hw w (List.mem_cons_of_mem _ hm)).trans (Nat.lt_succ_self _)
      obtain ⟨horder, hout⟩ :=
        ih (width := width + 1) (initial := ⟨true, width⟩) (Nat.lt_succ_self _) hrest
      refine ⟨⟨⟨hi, hw wire (List.mem_cons_self ..)⟩, horder⟩, ?_⟩
      simp only [circuitOr, List.length_cons]
      omega

/-- Disjunction gates compute the Boolean OR of the indicated wires. -/
theorem circuitOr_eval (a : Assignment) (initial : Lit) (wires : List Lit)
    (hw : ∀ wire ∈ wires, wire.var < a.length) :
    let result := circuitOr a.length initial wires
    result.2.eval (circuitTrace a result.1) = (initial.eval a || wires.any (Lit.eval a)) := by
  induction wires generalizing a initial with
  | nil => simp [circuitOr, circuitTrace]
  | cons wire rest ih =>
      let value := initial.eval a || wire.eval a
      let a' := a ++ [value]
      have hlen : a'.length = a.length + 1 := by simp [a']
      have hrest : ∀ w ∈ rest, w.var < a'.length := fun w hm => by
        rw [hlen]
        exact (hw w (List.mem_cons_of_mem _ hm)).trans (Nat.lt_succ_self _)
      have heval := ih a' ⟨true, a.length⟩ hrest
      dsimp only [circuitOr, circuitTrace, CircuitGate.eval]
      rw [← hlen, heval]
      have hvalue : (Lit.mk true a.length).eval a' = value := by
        change ((a ++ [value]).get a.length == true) = value
        simp only [Assignment.get, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases value <;> rfl
      have hstable : rest.any (Lit.eval a') = rest.any (Lit.eval a) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor <;> rintro ⟨w, hm, h⟩
        all_goals
          have heq : w.eval a' = w.eval a := Lit.eval_eq_of_agree a' a w (by
            have hrange := hw w (List.mem_cons_of_mem _ hm)
            simp only [a', Assignment.get, List.getElem?_append_left hrange])
          exact ⟨w, hm, by simpa only [heq] using h⟩
      rw [hvalue, hstable]
      exact Bool.or_assoc _ _ _

/-- Append a conjunction with no additional negation variables. -/
def circuitAnd (width : ℕ) (initial : Lit) (wires : List Lit) : List CircuitGate × Lit :=
  let result := circuitOr width (circuitComplement initial) (wires.map circuitComplement)
  (result.1, circuitComplement result.2)

/-- The conjunction adds one gate per additional wire. -/
theorem circuitAnd_length (width : ℕ) (initial : Lit) (wires : List Lit) :
    (circuitAnd width initial wires).1.length = wires.length := by
  rw [circuitAnd, circuitOr_length, List.length_map]

/-- Every instruction and the final output of a conjunction have in-range indices. -/
theorem circuitAnd_ordered {width : ℕ} {initial : Lit} {wires : List Lit}
    (hi : initial.var < width) (hw : ∀ wire ∈ wires, wire.var < width) :
    circuitGatesInOrder width (circuitAnd width initial wires).1 ∧
      (circuitAnd width initial wires).2.var < width + wires.length := by
  have hmap : ∀ wire ∈ wires.map circuitComplement, wire.var < width := by
    intro w hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact hw v hv
  obtain ⟨horder, hout⟩ := circuitOr_ordered (initial := circuitComplement initial) hi hmap
  exact ⟨horder, by simpa only [circuitAnd, circuitComplement, List.length_map] using hout⟩

/-- Conjunction gates compute the Boolean AND of their indicated wires. -/
theorem circuitAnd_eval (a : Assignment) (initial : Lit) (wires : List Lit)
    (hw : ∀ wire ∈ wires, wire.var < a.length) :
    let result := circuitAnd a.length initial wires
    result.2.eval (circuitTrace a result.1) = (initial.eval a && wires.all (Lit.eval a)) := by
  have hmap : ∀ wire ∈ wires.map circuitComplement, wire.var < a.length := by
    intro w hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact hw v hv
  simp only [circuitAnd, circuitComplement_eval, circuitOr_eval _ _ _ hmap, List.any_map]
  clear hmap hw
  have hdemorgan : (wires.any fun w => !w.eval a) = !wires.all (Lit.eval a) := by
    induction wires with
    | nil => rfl
    | cons wire rest ih =>
        simp only [List.any_cons, List.all_cons, ih, Bool.not_and]
  simp only [Function.comp_def, circuitComplement_eval]
  rw [hdemorgan]
  cases initial.eval a <;> cases wires.all (Lit.eval a) <;> rfl

end Permanents
