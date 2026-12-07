import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSampling
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmTarski
import SchubertSandwich.PolynomialSystems.Roadmaps.SignMoments

/-! # Detecting an entire univariate sign profile by signed root queries -/
namespace PolynomialSystems

open Finset Polynomial SignType

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem signedInteger_sign_eq (a : K) : signedInteger (sign a) = integerValueSign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [signedInteger, integerValueSign, sign_neg ha, ha.not_gt, ha.ne]
  · simp [signedInteger, integerValueSign]
  · simp [signedInteger, integerValueSign, sign_pos ha, ha, ha.ne']

private def signTypeOfOrdered : Option Bool → SignType
  | none => 0
  | some true => 1
  | some false => -1

omit [IsStrictOrderedRing K] in
private theorem signTypeOfOrdered_sign (a : K) : signTypeOfOrdered (orderedEvaluationSign a) =
    sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [orderedEvaluationSign_neg ha, sign_eq_neg_one_iff.mpr ha]
    rfl
  · simp [orderedEvaluationSign, signTypeOfOrdered]
  · rw [orderedEvaluationSign_pos ha, sign_eq_one_iff.mpr ha]
    rfl

private theorem integerValueSign_prod {ι : Type*} (s : Finset ι) (f : ι → K) :
    integerValueSign (∏ i ∈ s, f i) = ∏ i ∈ s, integerValueSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integerValueSign]
  | insert i s hi ih => simp only [Finset.prod_insert hi, integerValueSign_mul, ih]

private theorem integerValueSign_pow (a : K) (r : ℕ) :
    integerValueSign (a ^ r) = (integerValueSign a) ^ r := by
  induction r with
  | zero => simp [integerValueSign]
  | succ r ih => simp only [pow_succ, integerValueSign_mul, ih]

noncomputable section

/-- The product of the nonzero polynomials, omitting the identically zero tests. -/
def nonzeroSignProduct {ι : Type*} [Fintype ι] (p : ι → Polynomial K) : Polynomial K :=
  ∏ i, if p i = 0 then 1 else p i

private theorem nonzeroSignProduct_ne_zero {ι : Type*} [Fintype ι] (p : ι → Polynomial K) :
    nonzeroSignProduct p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => by by_cases h : p i = 0 <;> simp [h])

private theorem exists_profile_sample [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors
    K)
    {ι : Type*} [Fintype ι] (p : ι → Polynomial K) (x : K) :
    ∃ y : K, (orderedSamplingPolynomial (nonzeroSignProduct p)).IsRoot y ∧
      ∀ i, sign ((p i).eval y) = sign ((p i).eval x) := by
  let q i := if p i = 0 then 1 else p i
  have hdiv (i : ι) : q i ∣ nonzeroSignProduct p := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  obtain ⟨y, hy, he⟩ := exists_ordered_sign_sample_of_dvd hK (nonzeroSignProduct_ne_zero p) q hdiv x
  refine ⟨y, hy, fun i => ?_⟩
  by_cases hz : p i = 0
  · simp [hz]
  · have h := congrArg signTypeOfOrdered (he i)
    simpa only [q, ite_eq_right hz, signTypeOfOrdered_sign] using h

/-- The explicit signed-query sum that detects the given sign profile. -/
def signProfileWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Polynomial K) (pattern : ι → SignType) : ℤ :=
  ∑ power : ι → Fin 3, (∏ i, indicatorCoefficient (pattern i) (power i)) *
    orderedTarskiQuery (orderedSamplingPolynomial (nonzeroSignProduct p))
      (∏ i, p i ^ (power i).val)

/-- The signed-query computation tests whether some field element has
the specified signs on every input polynomial. -/
theorem signProfileWeight_pos_iff [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Polynomial K) (pattern : ι → SignType) :
    0 < signProfileWeight p pattern ↔ ∃ x : K, ∀ i, sign ((p i).eval x) = pattern i := by
  classical
  let sample := orderedSamplingPolynomial (nonzeroSignProduct p)
  have hs : sample ≠ 0 := orderedSamplingPolynomial_ne_zero (nonzeroSignProduct_ne_zero p)
  let signs (x : K) (i : ι) := sign ((p i).eval x)
  have hm (power : ι → Fin 3) :
      orderedTarskiQuery sample (∏ i, p i ^ (power i).val) =
        signMoment sample.roots.toFinset signs power := by
    rw [orderedTarskiQuery_eq hK hs]
    apply Finset.sum_congr rfl
    intro x _
    have heval : (∏ i, p i ^ (power i).val).eval x = ∏ i, ((p i).eval x) ^ (power i).val := by
      change evalRingHom x (∏ i, p i ^ (power i).val) = _
      rw [map_prod]
      exact Finset.prod_congr rfl (fun i _ => (evalRingHom x).map_pow (p i) (power i).val)
    rw [heval, integerValueSign_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [integerValueSign_pow, ← signedInteger_sign_eq]
  have hc := scaled_sign_count_eq_signMoments sample.roots.toFinset signs pattern
  have heq : signProfileWeight p pattern =
      2 ^ Fintype.card ι * ((sample.roots.toFinset.filter fun x => signs x =
        pattern).card : ℤ) := by
    rw [hc]
    unfold signProfileWeight
    exact Finset.sum_congr rfl (fun power _ => congrArg (_ * ·) (hm power))
  rw [heq, mul_pos_iff_of_pos_left (by positivity : (0 : ℤ) < 2 ^ Fintype.card ι),
    Int.natCast_pos, Finset.card_pos, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, congrFun hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, he⟩ := exists_profile_sample hK p x
    refine ⟨y, Multiset.mem_toFinset.mpr ((mem_roots hs).mpr hy), funext ?_⟩
    exact fun i => (he i).trans (hx i)

end

end PolynomialSystems
