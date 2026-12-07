import SchubertSandwich.PolynomialSystems.Elimination.ResultantLinearFactors
import Mathlib.Algebra.Polynomial.Splits

/-! # Linear factorization when the affine system has the full root count -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [Field K] [Infinite K] {n : ℕ}

/-- The set on which every equation of the affine system vanishes. -/
def affineZeroSet (f : Fin n → MvPolynomial (Fin n) K) : Set (Fin n → K) :=
  {x | ∀ i, aeval x (f i) = 0}

/-- With `d^n` distinct affine roots, the symbolic determinant factors into exactly their
monic linear forms, times a nonzero scalar. -/
theorem regular_resultant_factors (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d) (hR : symbolicResultant f d ≠ 0)
    (hfinite : (affineZeroSet f).Finite) (hcard : Nat.card (affineZeroSet f) = d ^ n) :
    letI := hfinite.fintype
    ∃ c : K, c ≠ 0 ∧ optionEquivLeft K (Fin n) (symbolicResultant f d) =
      Polynomial.C (C c) * ∏ x : affineZeroSet f, (Polynomial.X + Polynomial.C (affineLinearTail
        x.val)) := by
  classical
  let : Fintype (affineZeroSet f) := hfinite.fintype
  let Y := affineZeroSet f
  let R := symbolicResultant f d
  let p := optionEquivLeft K (Fin n) R
  let tails : Y → MvPolynomial (Fin n) K := fun x => -affineLinearTail x.val
  let T := Finset.univ.image tails
  have hp : p ≠ 0 := by
    intro h
    apply hR
    exact (optionEquivLeft K (Fin n)).injective (by simpa only [p, map_zero] using h)
  have hinj : Function.Injective tails := fun a b h =>
    Subtype.ext (affineLinearTail_injective (neg_injective h))
  have hT : T.card = d ^ n := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  have hsub : T ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
      (isRoot_symbolicResultant_of_affine_root f d hf y.val y.property))
  have hdegreeTotal : p.natDegree ≤ R.totalDegree := by
    rw [show p = optionEquivLeft K (Fin n) R from rfl, natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree _ _
  have htotal := (symbolicResultant_degree f d).totalDegree_le
  have hdeg : p.natDegree ≤ d ^ n := hdegreeTotal.trans htotal
  have hcounts : T.card ≤ p.roots.toFinset.card ∧
      p.roots.toFinset.card ≤ p.roots.card ∧ p.roots.card ≤ p.natDegree :=
    ⟨Finset.card_le_card hsub, Multiset.toFinset_card_le _, Polynomial.card_roots' _⟩
  have hrootsCard : p.roots.card = p.natDegree := by omega
  have hnd : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hset : T = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmultiset : p.roots = T.val := by
    rw [hset]
    exact (Multiset.dedup_eq_self.mpr hnd).symm
  have hsplit : p.Splits := Polynomial.splits_iff_card_roots.mpr hrootsCard
  have hleadBound := totalDegree_coeff_optionEquivLeft_add_le K (Fin n) R p.natDegree hdegreeTotal
  change p.leadingCoeff.totalDegree + p.natDegree ≤ R.totalDegree at hleadBound
  have hleadZero : p.leadingCoeff.totalDegree = 0 := by
    change R.totalDegree ≤ d ^ n at htotal
    omega
  let c := p.leadingCoeff.coeff 0
  have hc : p.leadingCoeff = C c := totalDegree_eq_zero_iff_eq_C.mp hleadZero
  have hcNe : c ≠ 0 := by
    intro he
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (by rw [hc, he, map_zero])
  refine ⟨c, hcNe, ?_⟩
  change p = _
  conv_lhs => rw [hsplit.eq_prod_roots, hc, hmultiset]
  change Polynomial.C (C c) * (∏ a ∈ T, (Polynomial.X - Polynomial.C a)) = _
  congr 1
  change (∏ a ∈ Finset.univ.image tails, (Polynomial.X - Polynomial.C a)) = _
  rw [Finset.prod_image (fun _ _ _ _ h => hinj h)]
  simp only [tails, map_neg, sub_neg_eq_add]
  apply Finset.prod_congr
  · ext x
    simp only [Finset.mem_univ]
  · intro x _
    rfl

end PolynomialSystems
