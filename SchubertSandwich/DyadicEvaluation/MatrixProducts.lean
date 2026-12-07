import SchubertSandwich.DyadicEvaluation.JetSums
import Mathlib.Data.Matrix.Mul

/-!
# Entrywise error bounds for matrix derivative products

Matrix jet multiplication is a finite sum of scalar jet products in each entry. Consequently
entrywise value and derivative errors have explicit bounds in the matrix dimension, without
requiring a submultiplicative norm on the matrix space.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The value and derivative arrays of a single matrix entry. -/
def matrixEntryJet {ι m n R : Type*} (a : SecondJet ι (Matrix m n R)) (i : m) (j : n) :
    SecondJet ι R := a.map (fun M => M i j)

/-- Each entry of a matrix jet product is a sum of ordered scalar jet products. -/
theorem matrixEntryJet_mul {ι n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (a b : SecondJet ι (Matrix n n R)) (i j : n) :
    matrixEntryJet (jetMul a b) i j =
      jetSum Finset.univ (fun k => jetMul (matrixEntryJet a i k) (matrixEntryJet b k j)) := by
  ext u v <;> simp only [matrixEntryJet, SecondJet.map_value, SecondJet.map_first,
    SecondJet.map_second, jetMul_value, jetMul_first, jetMul_second, jetSum_value,
    jetSum_first, jetSum_second, Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

/-- A common scalar norm bound for every entry of a matrix value and its derivative arrays. -/
def MatrixJetBound {ι n R : Type*} [Norm R] (a : SecondJet ι (Matrix n n R)) (M : ℝ) : Prop :=
  ∀ i j, JetBound (matrixEntryJet a i j) M

/-- A common error bound for every entry of two matrix values and their derivative arrays. -/
def MatrixJetClose {ι n R : Type*} [SeminormedAddCommGroup R]
    (a b : SecondJet ι (Matrix n n R)) (ε : ℝ) : Prop :=
  ∀ i j, JetClose (matrixEntryJet a i j) (matrixEntryJet b i j) ε

/-- Increasing the common entrywise matrix jet norm budget preserves the bound. -/
theorem MatrixJetBound.mono {ι n R : Type*} [Norm R]
    {a : SecondJet ι (Matrix n n R)} {M N : ℝ} (ha : MatrixJetBound a M) (hMN : M ≤ N) :
    MatrixJetBound a N := fun i j => (ha i j).mono hMN

/-- Increasing the common entrywise matrix jet error budget preserves the estimate. -/
theorem MatrixJetClose.mono {ι n R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι (Matrix n n R)} {ε δ : ℝ} (ha : MatrixJetClose a b ε) (hεδ : ε ≤ δ) :
    MatrixJetClose a b δ := fun i j => (ha i j).mono hεδ

/-- Entrywise matrix derivative error is symmetric. -/
theorem MatrixJetClose.symm {ι n R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι (Matrix n n R)} {ε : ℝ} (hab : MatrixJetClose a b ε) :
    MatrixJetClose b a ε := fun i j => (hab i j).symm

/-- A common matrix-jet norm bound transfers across entrywise approximation error. -/
theorem MatrixJetClose.bound {ι n R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι (Matrix n n R)} {ε M : ℝ}
    (hab : MatrixJetClose a b ε) (hb : MatrixJetBound b M) : MatrixJetBound a (M + ε) :=
  fun i j => (hab i j).bound (hb i j)

/-- Transposing all matrices preserves a common entrywise derivative norm bound. -/
theorem MatrixJetBound.transpose {ι n R : Type*} [Norm R]
    {a : SecondJet ι (Matrix n n R)} {M : ℝ} (ha : MatrixJetBound a M) :
    MatrixJetBound (a.map Matrix.transpose) M := fun i j => ha j i

/-- Transposing both derivative tables preserves their entrywise error bound. -/
theorem MatrixJetClose.transpose {ι n R : Type*} [SeminormedAddCommGroup R]
    {a b : SecondJet ι (Matrix n n R)} {ε : ℝ} (hab : MatrixJetClose a b ε) :
    MatrixJetClose (a.map Matrix.transpose) (b.map Matrix.transpose) ε := fun i j => hab j i

/-- Matrix jet multiplication increases its entrywise norm budget by four times the dimension. -/
theorem matrixJetMul_bound {ι n R : Type*} [Fintype n] [DecidableEq n] [SeminormedRing R]
    {a b : SecondJet ι (Matrix n n R)} {A B : ℝ}
    (ha : MatrixJetBound a A) (hb : MatrixJetBound b B) :
    MatrixJetBound (jetMul a b) (4 * Fintype.card n * A * B) := by
  intro i j
  rw [matrixEntryJet_mul]
  have h := jetSum_bound (s := (Finset.univ : Finset n))
    (fun k _ => jetMul_bound (ha i k) (hb k j))
  have heq : (Finset.univ : Finset n).card * (4 * A * B) =
      (4 : ℝ) * Fintype.card n * A * B := by rw [Finset.card_univ]; ring
  rw [heq] at h
  exact h

/-- Matrix jet multiplication propagates component errors with an explicit dimension factor. -/
theorem matrixJetMul_close {ι n R : Type*} [Fintype n] [DecidableEq n] [SeminormedRing R]
    {a a' b b' : SecondJet ι (Matrix n n R)} {A B ε δ : ℝ}
    (ha : MatrixJetBound a A) (hb' : MatrixJetBound b' B)
    (haerr : MatrixJetClose a a' ε) (hberr : MatrixJetClose b b' δ) :
    MatrixJetClose (jetMul a b) (jetMul a' b')
      (4 * Fintype.card n * (A * δ + ε * B)) := by
  intro i j
  rw [matrixEntryJet_mul, matrixEntryJet_mul]
  have h := jetSum_close (s := (Finset.univ : Finset n))
    (fun k _ => jetMul_close (ha i k) (hb' k j) (haerr i k) (hberr k j))
  have heq : (Finset.univ : Finset n).card * (4 * (A * δ + ε * B)) =
      (4 : ℝ) * Fintype.card n * (A * δ + ε * B) := by rw [Finset.card_univ]; ring
  rw [heq] at h
  exact h

/-- The identity matrix jet has all value and derivative entries bounded by one. -/
theorem matrixJetOne_bound {ι n R : Type*} [DecidableEq n]
    [SeminormedRing R] [NormOneClass R] :
    MatrixJetBound (jetOne : SecondJet ι (Matrix n n R)) 1 := by
  intro i j
  refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
  · change ‖(1 : Matrix n n R) i j‖ ≤ 1
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · change ‖(0 : R)‖ ≤ 1
    norm_num
  · change ‖(0 : R)‖ ≤ 1
    norm_num

/-- A finite product of bounded matrix jets has a dimension-dependent common entrywise bound. -/
theorem matrixJetProduct_bound {ι n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedRing R] [NormOneClass R] (factors : List (SecondJet ι (Matrix n n R)))
    {M : ℝ} (hf : ∀ a ∈ factors, MatrixJetBound a M) :
    MatrixJetBound (jetProduct factors) ((4 * Fintype.card n * M) ^ factors.length) := by
  induction factors with
  | nil => simpa only [jetProduct_nil, List.length_nil, pow_zero] using matrixJetOne_bound
  | cons a tail ih =>
    have ha := hf a List.mem_cons_self
    have htail := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    have h := matrixJetMul_bound ha htail
    have heq : 4 * (Fintype.card n : ℝ) * M * (4 * Fintype.card n * M) ^ tail.length =
        (4 * Fintype.card n * M) ^ (tail.length + 1) := by rw [pow_succ]; ring
    rw [heq] at h
    exact h

/-- Every matrix jet is within any nonnegative entrywise error budget of itself. -/
theorem MatrixJetClose.refl {ι n R : Type*} [SeminormedAddCommGroup R]
    (a : SecondJet ι (Matrix n n R)) {ε : ℝ} (hε : 0 ≤ ε) : MatrixJetClose a a ε :=
  fun i j => JetClose.refl (matrixEntryJet a i j) hε

/-- Finite matrix products propagate value, Jacobian and Hessian entry errors within a
dimension-dependent exponential guard-bit budget. -/
theorem matrixJetProduct_close {ι n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedRing R] [NormOneClass R]
    {approx exact : List (SecondJet ι (Matrix n n R))} {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hrel : List.Forall₂ (fun a b => MatrixJetClose a b ε) approx exact)
    (ha : ∀ a ∈ approx, MatrixJetBound a M) (hb : ∀ b ∈ exact, MatrixJetBound b M) :
    MatrixJetClose (jetProduct approx) (jetProduct exact)
      (ε * (4 * Fintype.card n * (M + 1)) ^ approx.length) := by
  induction hrel with
  | nil => simpa only [jetProduct_nil, List.length_nil, pow_zero, mul_one] using
      (MatrixJetClose.refl (jetOne : SecondJet ι (Matrix n n R)) hε)
  | @cons a b left right hab hrel ih =>
    have hahead := ha a List.mem_cons_self
    have hat := fun c hc => ha c (List.mem_cons_of_mem a hc)
    have hbt := fun c hc => hb c (List.mem_cons_of_mem b hc)
    have htail := ih hat hbt
    have hbound := matrixJetProduct_bound right hbt
    have h := matrixJetMul_close hahead hbound hab htail
    have hlength : left.length = right.length := hrel.length_eq
    rw [← hlength] at h
    have hdim : (0 : ℝ) ≤ 4 * Fintype.card n := by positivity
    have hp : (4 * (Fintype.card n : ℝ) * M) ^ left.length ≤
        (4 * Fintype.card n * (M + 1)) ^ left.length :=
      pow_le_pow_left₀ (mul_nonneg hdim hM) (by nlinarith) _
    have hscalar := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hε) hdim
    have hbudget : 4 * (Fintype.card n : ℝ) *
        (M * (ε * (4 * Fintype.card n * (M + 1)) ^ left.length) +
          ε * (4 * Fintype.card n * M) ^ left.length) ≤
          ε * (4 * Fintype.card n * (M + 1)) ^ (left.length + 1) := by
      rw [pow_succ]
      nlinarith only [hscalar]
    exact h.mono hbudget

end DyadicEvaluation
