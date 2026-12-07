import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.RecursionBudget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootEnumeration

/-! # Valid recursion nodes have a checked rational splitting contour -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial Classical ComplexConjugate

/-- The global root radius and separation leave room for all perturbations. -/
structure NeffRecursionBudget.Guard (b : NeffRecursionBudget) (radius separation : ℝ) : Prop where
  /-- Initial root radius is nonnegative. -/
  radius_nonneg : 0 ≤ radius
  /-- Every later root remains inside the dyadic cap with clearance. -/
  radius_room :
    radius + (b.initialDegree : ℝ) * b.error + 16 * (1 / 2 : ℝ) ^ b.clearanceBits ≤
      (2 : ℝ) ^ b.radiusBits
  /-- Distinct roots retain enough distance for clearance and matching. -/
  separation_room :
    2 * ((b.initialDegree : ℝ) + 1) * b.error + 160 * (1 / 2 : ℝ) ^ b.clearanceBits < separation

/-- The one-node radius and separation satisfy the geometric and matching guards. -/
theorem NeffRecursionBudget.Guard.atDegree {b : NeffRecursionBudget} {radius separation : ℝ}
    (h : b.Guard radius separation) (degree : ℕ) :
    let B := b.atDegree degree
    let r := b.nodeRadius radius degree
    let s := b.nodeSeparation separation degree
    0 ≤ r ∧ 16 * (B.clearance : ℝ) ≤ (B.cap : ℝ) - r ∧
      160 * (B.clearance : ℝ) < s ∧ 2 * b.error ≤ s := by
  let δ := (1 / 2 : ℝ) ^ b.clearanceBits
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : 0 ≤ b.error := by unfold NeffRecursionBudget.error; positivity
  have hn : (↑(b.initialDegree - degree : ℕ) : ℝ) ≤ b.initialDegree := by
    exact_mod_cast Nat.sub_le b.initialDegree degree
  have hx := mul_le_mul_of_nonneg_right hn he
  change 0 ≤ b.nodeRadius radius degree ∧
      16 * ((b.atDegree degree).clearance : ℝ) ≤ ((b.atDegree degree).cap : ℝ) -
        b.nodeRadius radius degree ∧
    160 * ((b.atDegree degree).clearance : ℝ) < b.nodeSeparation separation degree ∧
      2 * b.error ≤ b.nodeSeparation separation degree
  rw [NeffPanelBudget.clearance_cast, NeffPanelBudget.cap_cast]
  change 0 ≤ b.nodeRadius radius degree ∧ 16 * δ ≤ (2 : ℝ) ^ b.radiusBits - b.nodeRadius
    radius degree ∧
    160 * δ < b.nodeSeparation separation degree ∧ 2 * b.error ≤ b.nodeSeparation separation degree
  unfold NeffRecursionBudget.nodeRadius NeffRecursionBudget.nodeSeparation
  refine ⟨add_nonneg h.radius_nonneg (mul_nonneg (by positivity) he), ?_, ?_, ?_⟩
  · have hroom := h.radius_room
    change radius + (b.initialDegree : ℝ) * b.error + 16 * δ ≤ _ at hroom
    linarith
  · have hroom := h.separation_room
    change 2 * ((b.initialDegree : ℝ) + 1) * b.error + 160 * δ < separation at hroom
    nlinarith
  · have hroom := h.separation_room
    change 2 * ((b.initialDegree : ℝ) + 1) * b.error + 160 * δ < separation at hroom
    nlinarith

/-- A nonlinear valid real node supplies a passing rational split and the
reflection required by its two cone factors. -/
theorem NeffRecursionBudget.valid_select {b : NeffRecursionBudget} {radius separation : ℝ}
    (hguard : b.Guard radius separation) {p : ℚ[X]} (hp : b.Valid radius separation p)
    (hdeg : 2 ≤ p.natDegree) :
    let B := b.atDegree p.natDegree
    let P := (p.map (Rat.castHom ℝ)).map Complex.ofRealHom
    let roots := complexRootEnumeration P
    ∃ (reflect : Fin P.natDegree ≃ Fin P.natDegree) (s : RationalNeffSplit),
      (∀ i, roots (reflect i) = conj (roots i)) ∧ B.select p = some s ∧
      s.band < 2 * B.degree + 1 ∧
        NeffSplitGeometry roots P s B.cap ((1 / 2 : ℝ) ^ B.clearanceBits) := by
  let B := b.atDegree p.natDegree
  let pR := p.map (Rat.castHom ℝ)
  let P := pR.map Complex.ofRealHom
  let roots := complexRootEnumeration P
  have hP : P.Monic := (hp.monic.map (Rat.castHom ℝ)).map Complex.ofRealHom
  have hDeg : P.natDegree = p.natDegree :=
    (natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective pR).trans
      (natDegree_map_eq_of_injective (Rat.castHom ℝ).injective p)
  have hc : B.degree = Fintype.card (Fin P.natDegree) := by rw [Fintype.card_fin, hDeg]; rfl
  have hinj : Function.Injective roots := complexRootEnumeration_injective hp.separable
  obtain ⟨reflect, hReflect⟩ := complexRootEnumeration_reflection (hp.monic.map (Rat.castHom
    ℝ)).ne_zero
  have he : Function.Injective reflect := by
    intro i j hij
    apply hinj
    apply (starRingEnd ℂ).injective
    exact (hReflect i).symm.trans ((congrArg roots hij).trans (hReflect j))
  let e := Equiv.ofBijective reflect ⟨he, Finite.injective_iff_surjective.mp he⟩
  have heq (i : Fin P.natDegree) : roots (e i) = conj (roots i) := hReflect i
  have hd : pR.Separable := (separable_map Complex.ofRealHom).mp hp.separable
  obtain ⟨hn, hslack, hsep, _⟩ := hguard.atDegree p.natDegree
  obtain ⟨s, hs, hband, hg⟩ := B.select_spec roots hinj e heq hdeg hc
    ((separable_def pR).mp hd) (complexRootEnumeration_factor hP) hp.separable hn
    (fun i => hp.bounded (roots i) (complexRootEnumeration_isRoot hP.ne_zero i)) hslack
    (fun z w hz hw hne => hsep.trans_le (hp.separated z w hz hw hne))
  exact ⟨e, s, heq, hs, hband, hg⟩

end PolynomialSystems
