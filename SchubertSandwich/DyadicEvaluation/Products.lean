import SchubertSandwich.RationalRotations.Jet
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Quantitative bounds for derivative products

Common componentwise norm and error budgets propagate through the ordered product rule.
-/

namespace DyadicEvaluation

open RationalRotations

/-- A common norm bound for the value and both derivative arrays of a jet. -/
def JetBound {ι R : Type*} [Norm R] (a : SecondJet ι R) (M : ℝ) : Prop :=
  ‖a.value‖ ≤ M ∧ (∀ i, ‖a.first i‖ ≤ M) ∧ (∀ i j, ‖a.second i j‖ ≤ M)

/-- A common error bound for the value and both derivative arrays of two jets. -/
def JetClose {ι R : Type*} [SeminormedAddCommGroup R] (a b : SecondJet ι R) (ε : ℝ) : Prop :=
  ‖a.value - b.value‖ ≤ ε ∧ (∀ i, ‖a.first i - b.first i‖ ≤ ε) ∧
    (∀ i j, ‖a.second i j - b.second i j‖ ≤ ε)

/-- Increasing a common jet bound preserves it. -/
theorem JetBound.mono {ι R : Type*} [Norm R] {a : SecondJet ι R} {M N : ℝ}
    (ha : JetBound a M) (hMN : M ≤ N) : JetBound a N :=
  ⟨ha.1.trans hMN, fun i => (ha.2.1 i).trans hMN, fun i j => (ha.2.2 i j).trans hMN⟩

/-- Negating all components preserves their common norm bound. -/
theorem JetBound.neg {ι R : Type*} [SeminormedAddCommGroup R]
    {a : SecondJet ι R} {M : ℝ} (ha : JetBound a M) : JetBound (a.map Neg.neg) M := by
  simpa only [JetBound, SecondJet.map, norm_neg] using ha

/-- Increasing a common error bound preserves jet closeness. -/
theorem JetClose.mono {ι R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι R} {ε δ : ℝ} (ha : JetClose a b ε) (hεδ : ε ≤ δ) : JetClose a b δ :=
  ⟨ha.1.trans hεδ, fun i => (ha.2.1 i).trans hεδ, fun i j => (ha.2.2 i j).trans hεδ⟩

/-- Common componentwise jet error is symmetric. -/
theorem JetClose.symm {ι R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι R} {ε : ℝ} (hab : JetClose a b ε) : JetClose b a ε := by
  simpa only [JetClose, norm_sub_rev] using hab

/-- An approximation inherits the exact jet's bound plus its error. -/
theorem JetClose.bound {ι R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι R} {ε M : ℝ} (hab : JetClose a b ε) (hb : JetBound b M) :
    JetBound a (M + ε) := by
  have hnorm {x y : R} (hxy : ‖x - y‖ ≤ ε) (hy : ‖y‖ ≤ M) : ‖x‖ ≤ M + ε := by
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ M + ε := by linarith
  exact ⟨hnorm hab.1 hb.1, fun i => hnorm (hab.2.1 i) (hb.2.1 i),
    fun i j => hnorm (hab.2.2 i j) (hb.2.2 i j)⟩

/-- Negating both derivative arrays preserves their common error bound. -/
theorem JetClose.neg {ι R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι R} {ε : ℝ} (ha : JetClose a b ε) :
    JetClose (a.map Neg.neg) (b.map Neg.neg) ε := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · simpa only [SecondJet.map, neg_sub_neg, norm_sub_rev] using ha.1
  · simpa only [SecondJet.map, neg_sub_neg, norm_sub_rev] using ha.2.1 i
  · simpa only [SecondJet.map, neg_sub_neg, norm_sub_rev] using ha.2.2 i j

/-- Submultiplicativity bounds a product from bounds on its factors. -/
theorem norm_mul_bound {R : Type*} [SeminormedRing R] {a b : R} {A B : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B :=
  (norm_mul_le a b).trans (mul_le_mul ha hb (norm_nonneg b) ((norm_nonneg a).trans ha))

/-- The error in a product is bounded by component errors and the two other factor norms. -/
theorem norm_mul_error_bound {R : Type*} [SeminormedRing R] {a b c d : R}
    {A B ε δ : ℝ} (ha : ‖a‖ ≤ A) (hd : ‖d‖ ≤ B)
    (hac : ‖a - c‖ ≤ ε) (hbd : ‖b - d‖ ≤ δ) :
    ‖a * b - c * d‖ ≤ A * δ + ε * B := by
  calc
    ‖a * b - c * d‖ = ‖a * (b - d) + (a - c) * d‖ := by
      congr 1
      noncomm_ring
    _ ≤ ‖a * (b - d)‖ + ‖(a - c) * d‖ := norm_add_le _ _
    _ ≤ A * δ + ε * B := add_le_add (norm_mul_bound ha hbd) (norm_mul_bound hac hd)

/-- Multiplication of jets increases their common norm budget by at most four products. -/
theorem jetMul_bound {ι R : Type*} [SeminormedRing R] {a b : SecondJet ι R} {A B : ℝ}
    (ha : JetBound a A) (hb : JetBound b B) : JetBound (jetMul a b) (4 * A * B) := by
  have hAB : 0 ≤ A * B := mul_nonneg ((norm_nonneg a.value).trans ha.1)
    ((norm_nonneg b.value).trans hb.1)
  refine ⟨(norm_mul_bound ha.1 hb.1).trans (by nlinarith), ?_, ?_⟩
  · intro i
    have h := (norm_add_le _ _).trans
      (add_le_add (norm_mul_bound (ha.2.1 i) hb.1) (norm_mul_bound ha.1 (hb.2.1 i)))
    exact h.trans (by nlinarith)
  · intro i j
    have h := norm_add₄_le.trans
      (add_le_add (add_le_add (add_le_add (norm_mul_bound (ha.2.2 i j) hb.1)
        (norm_mul_bound (ha.2.1 i) (hb.2.1 j)))
        (norm_mul_bound (ha.2.1 j) (hb.2.1 i))) (norm_mul_bound ha.1 (hb.2.2 i j)))
    exact h.trans_eq (by ring)

/-- Errors in jet multiplication are bounded by four copies of the scalar product budget. -/
theorem jetMul_close {ι R : Type*} [SeminormedRing R]
    {a a' b b' : SecondJet ι R} {A B ε δ : ℝ}
    (ha : JetBound a A) (hb' : JetBound b' B)
    (haerr : JetClose a a' ε) (hberr : JetClose b b' δ) :
    JetClose (jetMul a b) (jetMul a' b') (4 * (A * δ + ε * B)) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans haerr.1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hberr.1
  have hA : 0 ≤ A := (norm_nonneg _).trans ha.1
  have hB : 0 ≤ B := (norm_nonneg _).trans hb'.1
  have hbudget : 0 ≤ A * δ + ε * B := add_nonneg (mul_nonneg hA hδ) (mul_nonneg hε hB)
  refine ⟨(norm_mul_error_bound ha.1 hb'.1 haerr.1 hberr.1).trans (by nlinarith), ?_, ?_⟩
  · intro i
    have hid : (jetMul a b).first i - (jetMul a' b').first i =
        (a.first i * b.value - a'.first i * b'.value) +
          (a.value * b.first i - a'.value * b'.first i) := by
      simp only [jetMul_first]
      noncomm_ring
    rw [hid]
    have h := (norm_add_le _ _).trans (add_le_add
      (norm_mul_error_bound (ha.2.1 i) hb'.1 (haerr.2.1 i) hberr.1)
      (norm_mul_error_bound ha.1 (hb'.2.1 i) haerr.1 (hberr.2.1 i)))
    exact h.trans (by nlinarith)
  · intro i j
    have hid : (jetMul a b).second i j - (jetMul a' b').second i j =
        (a.second i j * b.value - a'.second i j * b'.value) +
          (a.first i * b.first j - a'.first i * b'.first j) +
          (a.first j * b.first i - a'.first j * b'.first i) +
          (a.value * b.second i j - a'.value * b'.second i j) := by
      simp only [jetMul_second]
      noncomm_ring
    rw [hid]
    have h := norm_add₄_le.trans (add_le_add (add_le_add (add_le_add
      (norm_mul_error_bound (ha.2.2 i j) hb'.1 (haerr.2.2 i j) hberr.1)
      (norm_mul_error_bound (ha.2.1 i) (hb'.2.1 j) (haerr.2.1 i) (hberr.2.1 j)))
      (norm_mul_error_bound (ha.2.1 j) (hb'.2.1 i) (haerr.2.1 j) (hberr.2.1 i)))
      (norm_mul_error_bound ha.1 (hb'.2.2 i j) haerr.1 (hberr.2.2 i j)))
    exact h.trans_eq (by ring)

/-- Every jet is within any nonnegative error budget of itself. -/
theorem JetClose.refl {ι R : Type*} [SeminormedAddCommGroup R] (a : SecondJet ι R)
    {ε : ℝ} (hε : 0 ≤ ε) : JetClose a a ε := by
  exact ⟨by simpa only [sub_self, norm_zero] using hε,
    fun _ => by simpa only [sub_self, norm_zero] using hε,
    fun _ _ => by simpa only [sub_self, norm_zero] using hε⟩

end DyadicEvaluation
