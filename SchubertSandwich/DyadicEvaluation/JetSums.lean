import SchubertSandwich.DyadicEvaluation.Products

/-!
# Finite sums of derivative arrays

Finite sums act componentwise on values and derivative arrays. Common norm and error bounds
add over the summation set.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The componentwise sum of a finite family of second jets. -/
def jetSum {κ ι R : Type*} [AddCommMonoid R] (s : Finset κ) (f : κ → SecondJet ι R) :
    SecondJet ι R :=
  ⟨∑ k ∈ s, (f k).value, fun i => ∑ k ∈ s, (f k).first i,
    fun i j => ∑ k ∈ s, (f k).second i j⟩

/-- The value of a sum of jets is the sum of their values. -/
theorem jetSum_value {κ ι R : Type*} [AddCommMonoid R] (s : Finset κ)
    (f : κ → SecondJet ι R) : (jetSum s f).value = ∑ k ∈ s, (f k).value := rfl

/-- The first derivative array of a sum is the componentwise sum. -/
theorem jetSum_first {κ ι R : Type*} [AddCommMonoid R] (s : Finset κ)
    (f : κ → SecondJet ι R) (i : ι) : (jetSum s f).first i = ∑ k ∈ s, (f k).first i := rfl

/-- The second derivative array of a sum is the componentwise sum. -/
theorem jetSum_second {κ ι R : Type*} [AddCommMonoid R] (s : Finset κ)
    (f : κ → SecondJet ι R) (i j : ι) :
    (jetSum s f).second i j = ∑ k ∈ s, (f k).second i j := rfl

/-- Summing uniformly bounded terms multiplies the norm budget by the number of terms. -/
theorem norm_sum_bound {κ R : Type*} [SeminormedAddCommGroup R] (s : Finset κ)
    (f : κ → R) {M : ℝ} (hf : ∀ k ∈ s, ‖f k‖ ≤ M) :
    ‖∑ k ∈ s, f k‖ ≤ s.card * M := by
  refine (norm_sum_le s f).trans ?_
  calc
    ∑ k ∈ s, ‖f k‖ ≤ ∑ _k ∈ s, M := Finset.sum_le_sum hf
    _ = s.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A finite sum of uniformly bounded jets has the corresponding cardinality norm bound. -/
theorem jetSum_bound {κ ι R : Type*} [SeminormedAddCommGroup R] (s : Finset κ)
    {f : κ → SecondJet ι R} {M : ℝ} (hf : ∀ k ∈ s, JetBound (f k) M) :
    JetBound (jetSum s f) (s.card * M) :=
  ⟨norm_sum_bound s _ (fun k hk => (hf k hk).1),
    fun i => norm_sum_bound s _ (fun k hk => (hf k hk).2.1 i),
    fun i j => norm_sum_bound s _ (fun k hk => (hf k hk).2.2 i j)⟩

/-- A finite sum of approximate jets adds their common error budgets. -/
theorem jetSum_close {κ ι R : Type*} [SeminormedAddCommGroup R] (s : Finset κ)
    {f g : κ → SecondJet ι R} {ε : ℝ} (hf : ∀ k ∈ s, JetClose (f k) (g k) ε) :
    JetClose (jetSum s f) (jetSum s g) (s.card * ε) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · change ‖(∑ k ∈ s, (f k).value) - ∑ k ∈ s, (g k).value‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    exact norm_sum_bound s _ (fun k hk => (hf k hk).1)
  · change ‖(∑ k ∈ s, (f k).first i) - ∑ k ∈ s, (g k).first i‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    exact norm_sum_bound s _ (fun k hk => (hf k hk).2.1 i)
  · change ‖(∑ k ∈ s, (f k).second i j) - ∑ k ∈ s, (g k).second i j‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    exact norm_sum_bound s _ (fun k hk => (hf k hk).2.2 i j)

end DyadicEvaluation
