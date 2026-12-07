import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.CertifiedFactor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.FactorPerturbation
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.MatchingInvariants

/-! # Root matching after one rounded child factor -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial Classical ComplexConjugate

/-- A child has the exact degree of its cone and one nearby root for each
cone root. -/
theorem NeffPanelBudget.childRootMatching {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (reflect : ι ≃ ι) (hconj : ∀ i, roots (reflect i) = conj (roots i))
    (b : NeffPanelBudget) (hn : 0 < b.degree) (hdegree : b.degree = Fintype.card ι)
    {p : ℚ[X]} (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (s : RationalNeffSplit) (hs : s.band < 2 * b.degree + 1) {cap : ℝ}
    (hgeom : NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom)
      s cap ((1 / 2 : ℝ) ^ b.clearanceBits))
    (hcapExp : cap ≤ (2 : ℝ) ^ b.radiusBits) (hbound : ∀ i, ‖roots i‖ ≤ cap)
    (hsep : ∀ i j, i ≠ j → 2 * (1 / 2 : ℝ) ^ b.matchingBits ≤ ‖roots i - roots j‖)
    (side : Bool) :
    let q := b.evaluateFactor p s side
    let Q := (q.map (Rat.castHom ℝ)).map Complex.ofRealHom
    let S := {i : ι // splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)}
    q.Monic ∧ 24 * q.natDegree ≤ 23 * b.degree ∧
      ∃ f : S ≃ Fin Q.natDegree,
        ∀ i, ‖roots i.val - complexRootEnumeration Q (f i)‖ < (1 / 2 : ℝ) ^ b.matchingBits := by
  let q := b.evaluateFactor p s side
  let Q := (q.map (Rat.castHom ℝ)).map Complex.ofRealHom
  let pred := fun i : ι => splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)
  let S := {i : ι // pred i}
  let source := fun i : S => roots i.val
  obtain ⟨hq, hqd, hbalance, hcoeff⟩ :=
    b.evaluateFactor_spec roots reflect hconj hn hdegree hfac s hs hgeom hcapExp hbound side
  refine ⟨hq, hbalance, ?_⟩
  have hd : Q.natDegree = Fintype.card S := by
    change ((q.map (Rat.castHom ℝ)).map Complex.ofRealHom).natDegree = Fintype.card S
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective,
      natDegree_map_eq_of_injective (Rat.castHom ℝ).injective, hqd]
    exact (Fintype.card_subtype pred).symm
  have hsize : Fintype.card S ≤ b.degree := (Fintype.card_subtype_le pred).trans hdegree.ge
  have ht (j : ℕ) : ‖Q.coeff j - (∏ i : S, (X - C (source i))).coeff j‖ ≤
      (1 / 2 : ℝ) ^ b.coefficientBits := by
    have he : (∏ i : S, (X - C (source i))) = ∏ i ∈ univ.filter pred, (X - C (roots i)) := by
      rw [Finset.prod_subtype (p := pred) _ (by simp)]
    rw [he]
    exact hcoeff j
  exact b.matchRoundedFactor source ((hq.map (Rat.castHom ℝ)).map Complex.ofRealHom)
    hd hsize (fun i => (hbound i.val).trans hcapExp)
    (fun i j hij => hsep i.val j.val (fun h => hij (Subtype.ext h))) ht

/-- Bounds for an entire child follow from the matching and the source bounds. -/
theorem childRootBounds {ι : Type*} (source : ι → ℂ) {q : ℂ[X]} (hq : q ≠ 0)
    (f : ι ≃ Fin q.natDegree) {ε radius separation : ℝ}
    (hclose : ∀ i, ‖source i - complexRootEnumeration q (f i)‖ < ε)
    (hbound : ∀ i, ‖source i‖ ≤ radius)
    (hsep : ∀ i j, i ≠ j → separation ≤ ‖source i - source j‖) :
    (∀ z, q.IsRoot z → ‖z‖ < radius + ε) ∧
    (∀ z w, q.IsRoot z → q.IsRoot w → z ≠ w → separation - 2 * ε < ‖z - w‖) := by
  obtain ⟨hB, hs⟩ := matching_radius_separation source (complexRootEnumeration q) f hclose
    hbound hsep
  constructor
  · intro z hz
    obtain ⟨i, rfl⟩ := exists_complexRootEnumeration_eq hq hz
    exact hB i
  · intro z w hz hw hne
    obtain ⟨i, rfl⟩ := exists_complexRootEnumeration_eq hq hz
    obtain ⟨j, rfl⟩ := exists_complexRootEnumeration_eq hq hw
    exact hs i j (fun h => hne (congrArg (complexRootEnumeration q) h))

end PolynomialSystems
