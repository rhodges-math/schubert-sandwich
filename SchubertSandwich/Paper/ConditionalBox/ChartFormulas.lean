import SchubertSandwich.Paper.ConditionalBox.ChartSelection

/-! # The signed angle charts and the product box parametrization -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

/-- The signed angle formulas have bounded positive derivative, with closed semicircle
images that cover the circle. -/
theorem targetBoxAngle_coordinates :
    (∀ v : ℝ, targetBoxAngle false v = ((Real.arctan v / Real.pi : ℝ) : UnitAddCircle) ∧
      targetBoxAngle true v = ((Real.arctan v / Real.pi + 1 / 2 : ℝ) : UnitAddCircle)) ∧
    (∀ (negative : Bool) (v : ℝ),
      let lift := fun x : ℝ => Real.arctan x / Real.pi + if negative then 1 / 2 else 0
      deriv lift v = 1 / (Real.pi * (1 + v ^ 2)) ∧
        0 < 1 / (Real.pi * (1 + v ^ 2)) ∧ 1 / (Real.pi * (1 + v ^ 2)) ≤ 1) ∧
    (∀ (negative : Bool) (θ : UnitAddCircle), θ ∈ targetBoxAngle negative '' Icc (-1 : ℝ) 1 ↔
      if negative then (AddCircle.toCircle θ : ℂ).re ≤ 0 else 0 ≤ (AddCircle.toCircle θ : ℂ).re) ∧
    (∀ θ : UnitAddCircle, ∃ (negative : Bool) (v : ℝ), v ∈ Icc (-1 : ℝ) 1 ∧
      targetBoxAngle negative v = θ) :=
  ⟨targetBoxAngle_formulas, targetBoxAngle_lift_derivative, targetBoxAngle_image,
    targetBoxAngle_cover⟩

/-- The product box preserves the radii and uses the signed angle in each of the
three angular blocks. On each domain the resulting evaluation and its derivative
admit rational programs of size bounded by one fixed polynomial in the rank. -/
theorem targetBoxParametrization_spec :
    (∀ (n : ℕ) (x : Fin d[n] → ℝ), x ∈ targetBoxDomain n ↔
      ∀ k, x k ∈ Icc (if k.val < n * (n - 1) then 0 else -1) 1) ∧
    (∀ {n : ℕ} (negative : Fin d[n] → Bool) (u v w : Equiv.Perm (Fin n))
      (bal : length w = length u + length v) (x : targetBoxDomain n),
      let idx := fun i => finCongr (schubertWords_dimension u v w bal)
        (sourceIndexEquiv (schubertWords u v w) i)
      let ω := targetBoxParam negative u v w bal x
      (∀ i, (ω.1 i : ℝ) = x.val (idx (.inl i))) ∧
      (∀ i, let k := idx (.inr (.inl i))
        ω.2.1 i = targetBoxAngle (negative k) (x.val k)) ∧
      (∀ i, let k := idx (.inr (.inr (.inl i)))
        ω.2.2.1 i = targetBoxAngle (negative k) (x.val k)) ∧
      (∀ i, let k := idx (.inr (.inr (.inr i)))
        ω.2.2.2 i = targetBoxAngle (negative k) (x.val k))) ∧
    (∀ {n : ℕ} (negative : Fin d[n] → Bool) (u v w : Equiv.Perm (Fin n))
      (bal : length w = length u + length v) (x : targetBoxDomain n),
      targetBoxMap negative u v w bal x.val = evIm u v w (targetBoxParam negative u v w bal x)) ∧
    (∃ exponent : ℕ, ∀ {n : ℕ}, 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
      (bal : length w = length u + length v) (chart : TargetChart n),
      ∃ (program : TargetRationalProgram chart.Free)
        (outputs : Fin d[n] → Fin program.size)
        (columns : Fin d[n] → chart.Free → Fin program.size),
        program.size ≤ (n + 1) ^ exponent ∧
        program.Valid chart.domain ((n + 1) ^ exponent) ∧
        ∀ x ∈ chart.domain,
          (∀ i, program.eval x (outputs i) =
            targetBoxMap chart.negative u v w bal (chart.coordinate x) i) ∧
          ∀ i j, program.eval x (columns i j) =
            fderiv ℝ (targetBoxMap chart.negative u v w bal) (chart.coordinate x)
              (Pi.single j.val 1) i) := by
  refine ⟨fun _ _ => Iff.rfl, ?_, @targetBoxMap_eq_evIm, targetBoxRationalCircuits_spec⟩
  intro n negative u v w bal x idx ω
  let words := schubertWords u v w
  have hRadius (i : Fin words.size) : (idx (.inl i)).val < n * (n - 1) :=
    (schubertSource_radial_iff u v w bal _).mp ⟨i, rfl⟩
  have hAngle (i : Fin words.size ⊕ (Fin n ⊕ Fin n)) :
      ¬ (idx (.inr i)).val < n * (n - 1) := by
    intro h
    obtain ⟨j, hj⟩ := (schubertSource_radial_iff u v w bal _).mpr h
    let e := (sourceIndexEquiv words).trans (finCongr (schubertWords_dimension u v w bal))
    exact Sum.inl_ne_inr (e.injective hj)
  have angle (i : Fin words.size ⊕ (Fin n ⊕ Fin n)) :
      (targetBoxNormalizedLift negative x.val (idx (.inr i)) : UnitAddCircle) =
        targetBoxAngle (negative (idx (.inr i))) (x.val (idx (.inr i))) := by
    rw [targetBoxNormalizedLift, ite_eq_right (hAngle i), circle_normalizedAngle]
  refine ⟨?_, fun i => angle (.inl i), fun i => angle (.inr (.inl i)),
    fun i => angle (.inr (.inr i))⟩
  intro i
  change targetBoxNormalizedLift negative x.val (idx (.inl i)) = x.val (idx (.inl i))
  exact ite_eq_left (hRadius i)

end Sandwich
