import SchubertSandwich.Permanents.ConstraintMultigraphExampleData
import SchubertSandwich.Permanents.ConstraintMultigraphExampleWeights

/-! # The exterior incidence choices for the disjunction graph

At each ternary constraint, one incidence enters C and one leaves D. These
choices are independent among the three ternary constraints. The unary
constraint fixes both of its incidences.
-/

namespace Permanents

open scoped BigOperators

private def ternaryOccurrence (c i : Fin 3) : Fin 10 :=
  ⟨3 * c.val + i.val, by
    have := c.isLt
    have := i.isLt
    omega⟩

private theorem ternaryOccurrence_components (c i : Fin 3) :
    (ternaryOccurrence c i).val / 3 = c.val ∧ (ternaryOccurrence c i).val % 3 = i.val := by
  have := i.isLt
  change (3 * c.val + i.val) / 3 = c.val ∧ (3 * c.val + i.val) % 3 = i.val
  omega

/-- The incoming C index and outgoing D index at each of the three ternary constraints. -/
abbrev ConstraintMultigraphExampleChoice := Fin 3 → Fin 3 × Fin 3

/-- The port directions fixed by the ternary choices and the unary target. -/
def constraintMultigraphExamplePorts (x : ConstraintMultigraphExampleChoice) :
    Fin 10 × Bool → Bool := fun (i, side) =>
  if hi : i.val < 9 then
    let c : Fin 3 := ⟨i.val / 3, by omega⟩
    let j : Fin 3 := ⟨i.val % 3, by omega⟩
    if side then decide (j ≠ (x c).2) else decide (j = (x c).1)
  else side

private theorem constraintMultigraphExamplePorts_at (x : ConstraintMultigraphExampleChoice)
    (c i : Fin 3) (side : Bool) :
    constraintMultigraphExamplePorts x (ternaryOccurrence c i, side) =
      if side then decide (i ≠ (x c).2) else decide (i = (x c).1) := by
  have hc := c.isLt
  have hi := i.isLt
  have hlt : (ternaryOccurrence c i).val < 9 := by
    change 3 * c.val + i.val < 9
    omega
  rw [constraintMultigraphExamplePorts, dite_eq_left hlt]
  obtain ⟨hquo, hmod⟩ := ternaryOccurrence_components c i
  rw [show (⟨(ternaryOccurrence c i).val / 3, by omega⟩ : Fin 3) = c from Fin.ext hquo,
    show (⟨(ternaryOccurrence c i).val % 3, by omega⟩ : Fin 3) = i from Fin.ext hmod]

private theorem oneBit_iff (f : Fin 3 → Bool) :
    (∑ i, (f i).toNat) = 1 ↔ ∃ p : Fin 3, ∀ i, f i = decide (i = p) := by
  have hsum : (∑ i, (f i).toNat) =
      (Finset.univ.filter fun i => f i = true).card := by
    calc
      _ = ∑ i, if f i = true then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        cases f i <;> rfl
      _ = _ := by
        rw [Finset.sum_boole]
        rfl
  rw [hsum, Finset.card_eq_one]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun i => ?_⟩
    have h : f i = true ↔ i = p := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        using (Iff.of_eq (congrArg (fun s : Finset (Fin 3) => i ∈ s) hp))
    cases hf : f i <;> by_cases he : i = p <;> simp_all
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    ext i
    simp [hp i]

private theorem twoBits_iff (f : Fin 3 → Bool) :
    (∑ i, (f i).toNat) = 2 ↔ (∑ i, (!f i).toNat) = 1 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> decide

private def portInDegree (ports : Fin 10 × Bool → Bool) (c : Fin 4) (side : Bool) : ℕ :=
  ∑ i : Fin 10, if constraintMultigraphExampleSystem.clause i = c then
    (ports (i, if constraintMultigraphExampleSystem.sign i then side else !side)).toNat else 0

private theorem portInDegree_ternary (ports : Fin 10 × Bool → Bool) (c : Fin 3) (side : Bool) :
    portInDegree ports c.castSucc side =
      ∑ i : Fin 3, (ports (ternaryOccurrence c i, side)).toNat := by
  fin_cases c <;> cases side <;>
    simp [portInDegree, constraintMultigraphExampleSystem, ternaryOccurrence, Fin.sum_univ_succ]

private theorem portInDegree_unary (ports : Fin 10 × Bool → Bool) (side : Bool) :
    portInDegree ports 3 side = (ports (9, !side)).toNat := by
  cases side <;> simp [portInDegree, constraintMultigraphExampleSystem, Fin.sum_univ_succ]

private theorem portTargets_iff (ports : Fin 10 × Bool → Bool) :
    constraintMultigraphExampleSystem.ConstraintPortTargets ports ↔
      (∀ c : Fin 3,
        (∑ i : Fin 3, (ports (ternaryOccurrence c i, false)).toNat) = 1 ∧
        (∑ i : Fin 3, (!(ports (ternaryOccurrence c i, true))).toNat) = 1) ∧
      ports (9, false) = false ∧ ports (9, true) = true := by
  have hcount (c : Fin 3) : fibreCount constraintMultigraphExampleSystem.clause c.castSucc = 3 := by
    fin_cases c <;> decide
  have hlast : fibreCount constraintMultigraphExampleSystem.clause 3 = 1 := by decide
  change (∀ c side, portInDegree ports c side =
    if side then fibreCount constraintMultigraphExampleSystem.clause c - 1 else 1) ↔ _
  constructor
  · intro hp
    refine ⟨fun c => ⟨?_, (twoBits_iff _).mp ?_⟩, ?_, ?_⟩
    · simpa only [portInDegree_ternary, Bool.false_eq_true, ite_false] using hp c.castSucc false
    · simpa only [portInDegree_ternary, hcount, ite_true, Nat.reduceSub] using hp c.castSucc true
    · have hh := hp 3 true
      rw [portInDegree_unary, hlast] at hh
      cases h : ports (9, false) <;> simp_all
    · have hh := hp 3 false
      rw [portInDegree_unary] at hh
      cases h : ports (9, true) <;> simp_all
  · rintro ⟨hternary, hA, hB⟩ c side
    by_cases h : c.val < 3
    · let j : Fin 3 := ⟨c.val, h⟩
      have hj : j.castSucc = c := rfl
      rw [← hj, portInDegree_ternary, hcount]
      cases side
      · exact (hternary j).1
      · exact (twoBits_iff _).mpr (hternary j).2
    · have hc : c = 3 := Fin.ext (by have := c.isLt; omega)
      rw [hc, portInDegree_unary, hlast]
      cases side <;> simp [hA, hB]

private theorem examplePorts_targets (x : ConstraintMultigraphExampleChoice) :
    constraintMultigraphExampleSystem.ConstraintPortTargets
      (constraintMultigraphExamplePorts x) := by
  apply (portTargets_iff _).mpr
  refine ⟨fun c => ⟨(oneBit_iff _).mpr ⟨(x c).1, ?_⟩, (oneBit_iff _).mpr ⟨(x c).2, ?_⟩⟩,
    rfl, rfl⟩
  · intro i
    rw [constraintMultigraphExamplePorts_at]
    rfl
  · intro i
    rw [constraintMultigraphExamplePorts_at]
    by_cases h : i = (x c).2 <;> simp [h]

/-- The 729 ternary choices are exactly the exterior incidence directions
that satisfy the four constraint vertices on each side. -/
noncomputable def constraintMultigraphExamplePortEquiv :
    ConstraintMultigraphExampleChoice ≃
      {p : Fin 10 × Bool → Bool // constraintMultigraphExampleSystem.ConstraintPortTargets p} :=
  Equiv.ofBijective (fun x => ⟨constraintMultigraphExamplePorts x, examplePorts_targets x⟩) (by
    constructor
    · intro x y h
      have he := congrArg Subtype.val h
      funext c
      apply Prod.ext
      · have hh := congrFun he (ternaryOccurrence c (x c).1, false)
        simpa [constraintMultigraphExamplePorts_at] using hh.symm
      · have hh := congrFun he (ternaryOccurrence c (x c).2, true)
        simpa [constraintMultigraphExamplePorts_at] using hh.symm
    · intro ⟨p, hp⟩
      obtain ⟨hternary, hA, hB⟩ := (portTargets_iff _).mp hp
      have hc (c : Fin 3) := (oneBit_iff _).mp (hternary c).1
      have hd (c : Fin 3) := (oneBit_iff _).mp (hternary c).2
      let x : ConstraintMultigraphExampleChoice := fun c => ((hc c).choose, (hd c).choose)
      refine ⟨x, Subtype.ext ?_⟩
      funext q
      obtain ⟨i, side⟩ := q
      change constraintMultigraphExamplePorts x (i, side) = p (i, side)
      by_cases h : i.val < 9
      · let c : Fin 3 := ⟨i.val / 3, by omega⟩
        let j : Fin 3 := ⟨i.val % 3, by omega⟩
        have hi : ternaryOccurrence c j = i := Fin.ext (by
          change 3 * (i.val / 3) + i.val % 3 = i.val
          omega)
        rw [← hi, constraintMultigraphExamplePorts_at]
        cases side
        · exact ((hc c).choose_spec j).symm
        · have hh := (hd c).choose_spec j
          change (!(p (ternaryOccurrence c j, true))) = decide (j = (x c).2) at hh
          cases hport : p (ternaryOccurrence c j, true) <;>
            by_cases h' : j = (x c).2 <;> simp_all
      · have hi : i = 9 := Fin.ext (by have := i.isLt; omega)
        subst i
        cases side
        · exact hA.symm
        · exact hB.symm)

end Permanents
