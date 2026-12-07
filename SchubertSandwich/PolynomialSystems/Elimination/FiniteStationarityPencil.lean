import SchubertSandwich.PolynomialSystems.Elimination.ElementaryMinorWeights
import SchubertSandwich.PolynomialSystems.Elimination.FiniteAffineQuotient
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Generic finiteness of the deformed active-constraint stationarity set -/

namespace PolynomialSystems

open MvPolynomial Matrix Set
open scoped Classical

variable {ι : Type*} [Fintype ι] {n d : ℕ}

/-- The diagonal deformation makes the active constraints and the vanishing maximal
minors a finite system outside a finite parameter set. The higher elementary equations
are formed from weighted minors and control projective infinity. -/
theorem exists_finite_activeStationarity_pencil (hn : 0 < n) (hd : 1 < d)
    (a : Option ι → ℝ) (ha : ∀ i, 0 < a i) (haInj : Function.Injective a)
    (G : Option ι → MvPolynomial (Fin n) (Polynomial ℂ))
    (hdegree : ∀ t i, (specializePolynomial t (G i)).totalDegree ≤ d)
    (hbase : ∀ i, specializePolynomial 1 (G i) = diagonalMomentConstraint d (a i : ℂ)) :
    ∃ q : Polynomial ℂ, q.eval 1 = 1 ∧ ∀ t, q.eval t ≠ 0 →
      {x : Fin n → ℂ | (∀ i : ι, aeval x (specializePolynomial t (G (some i))) = 0) ∧
        ∀ c : Option ι ↪ Fin n, aeval x
          (gradientMinor (fun i => specializePolynomial t (G i)) c) = 0}.Finite := by
  let H := {ℓ : Fin (n + 1) // Fintype.card (Option ι) ≤ ℓ.val}
  let A := fun ℓ : H => (Finset.univ : Finset (Fin n)).powersetCard ℓ.val.val
  have hcols (ℓ : H) (B : A ℓ) : ∃ c : Option ι ↪ Fin n, ∀ i, c i ∈ B.val := by
    have he : B.val.card = ℓ.val.val := (Finset.mem_powersetCard.mp B.property).2
    have hc : Fintype.card (Option ι) ≤ B.val.card := he.symm ▸ ℓ.property
    obtain ⟨c, h⟩ := Function.Embedding.exists_of_card_le_finset hc
    exact ⟨c, fun i => h (mem_range_self i)⟩
  choose c hc using hcols
  have hweights (ℓ : H) : ∃ w : A ℓ → ℂ, (∀ B, w B ≠ 0) ∧
      elementaryPowerPolynomial (d - 1) ℓ.val.val =
        ∑ B : A ℓ, C (w B) * weightedGradientMinor
          (fun i => diagonalMomentConstraint d (a i : ℂ)) d B.val (c ℓ B) :=
    exists_elementaryPower_minor_weights d (Nat.zero_lt_of_lt hd) a ha haInj ℓ.val.val
      (c ℓ) (hc ℓ)
  choose w _ hweq using hweights
  let high := fun ℓ : H => ∑ B : A ℓ,
    C (Polynomial.C (w ℓ B)) * weightedGradientMinor G d B.val (c ℓ B)
  let F : ι ⊕ H → MvPolynomial (Fin n) (Polynomial ℂ) := Sum.elim (fun i => G (some i)) high
  let deg : ι ⊕ H → ℕ := Sum.elim (fun _ => d) (fun ℓ => ℓ.val.val * (d - 1))
  have hhigh (t : ℂ) (ℓ : H) : specializePolynomial t (high ℓ) =
      ∑ B : A ℓ, C (w ℓ B) *
        weightedGradientMinor (fun i => specializePolynomial t (G i)) d B.val (c ℓ B) := by
    change map (Polynomial.evalRingHom t) (∑ B : A ℓ,
      C (Polynomial.C (w ℓ B)) * weightedGradientMinor G d B.val (c ℓ B)) = _
    simp only [map_sum, map_mul, map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      map_weightedGradientMinor, specializePolynomial]
  have hdegreeF (t : ℂ) (k : ι ⊕ H) : (specializePolynomial t (F k)).totalDegree ≤ deg k := by
    cases k with
    | inl i => exact hdegree t (some i)
    | inr ℓ =>
      change (specializePolynomial t (high ℓ)).totalDegree ≤ _
      rw [hhigh]
      apply totalDegree_finsetSum_le
      intro B _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      have he : B.val.card = ℓ.val.val := (Finset.mem_powersetCard.mp B.property).2
      change _ ≤ ℓ.val.val * (d - 1)
      rw [← he]
      exact weightedGradientMinor_totalDegree_le _ d (hdegree t) _ _ (hc ℓ B)
  have hpositive : ∃ i, 0 < deg i := by
    cases isEmpty_or_nonempty ι with
    | inl h =>
      have hi : Fintype.card (Option ι) = 1 := by rw [Fintype.card_option,
        Fintype.card_of_isEmpty, zero_add]
      let ℓ : H := ⟨⟨1, Nat.succ_lt_succ hn⟩, hi.le⟩
      exact ⟨Sum.inr ℓ, by change 0 < 1 * (d - 1); omega⟩
    | inr h =>
      obtain ⟨i⟩ := h
      exact ⟨Sum.inl i, Nat.zero_lt_of_lt hd⟩
  have hnoInfinity (x : Fin n → ℂ) (hx : ∀ i,
      aeval x (homogeneousComponent (deg i) (specializePolynomial 1 (F i))) = 0) : x = 0 := by
    have hA (i : ι) : (projectiveLift 0 x) none ^ d +
        ∑ j : Fin n, (a (some i) : ℂ) ^ (j.val + 1) * (projectiveLift 0 x) (some j) ^ d = 0 := by
      have h := hx (Sum.inl i)
      change aeval x (homogeneousComponent d (specializePolynomial 1 (G (some i)))) = 0 at h
      rw [hbase, diagonalMomentConstraint_top (Nat.zero_lt_of_lt hd)] at h
      simpa only [map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_pow, aeval_X,
        projectiveLift_none, projectiveLift_some, zero_pow (Nat.zero_lt_of_lt hd).ne',
          zero_add] using h
    have hE (ℓ : ℕ) (hl : Fintype.card ι < ℓ) (hle : ℓ ≤ n) :
        elementaryOfCoordinates (fun j : Fin n => x j ^ (d - 1)) ℓ = 0 := by
      let l : H := ⟨⟨ℓ, Nat.lt_succ_of_le hle⟩, by
        simpa only [Fintype.card_option] using Nat.succ_le_of_lt hl⟩
      have h := hx (Sum.inr l)
      change aeval x (homogeneousComponent (ℓ * (d - 1)) (specializePolynomial 1 (high l))) = 0 at h
      have h1 : specializePolynomial 1 (high l) = elementaryPowerPolynomial (d - 1) ℓ := by
        rw [hhigh]
        simp_rw [hbase]
        exact (hweq l).symm
      rwa [h1, homogeneousComponent_eq_self (elementaryPowerPolynomial_homogeneous _ _),
        aeval_elementaryPowerPolynomial] at h
    have hzero := eq_zero_at_infinity_of_moment_elementary (fun i => a (some i))
      (fun i => ha (some i)) (fun i j hij => Option.some.inj (haInj hij)) (projectiveLift 0 x) hd
        rfl hA hE
    funext j
    exact congrFun hzero (some j)
  obtain ⟨q, hq, hfinite⟩ := exists_finite_affine_fiber_certificate F deg 1 hdegreeF hpositive
    hnoInfinity
  refine ⟨q, hq, fun t ht => (hfinite t ht).subset ?_⟩
  intro x hx k
  cases k with
  | inl i => exact hx.1 i
  | inr ℓ =>
    change aeval x (specializePolynomial t (high ℓ)) = 0
    rw [hhigh, map_sum]
    apply Finset.sum_eq_zero
    intro B _
    rw [weightedGradientMinor, map_mul, map_mul, hx.2 (c ℓ B), mul_zero, mul_zero]

end PolynomialSystems
