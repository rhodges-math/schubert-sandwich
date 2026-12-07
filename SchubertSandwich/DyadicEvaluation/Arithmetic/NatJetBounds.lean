import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetScalarMaps

/-!
# Integer width budgets for finite matrix derivative products

If factor components have at most `B` binary magnitude bits, each matrix product step adds at
most `B+n+2` bits. A linear budget in the factor count contains every intermediate derivative.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming

/-- A common integer magnitude bound on all entries inside finite matrix and derivative ranges. -/
def NatMatrixJetAbsBound (n d : ℕ) (a : NatMatrixJet ℤ) (M : ℤ) : Prop :=
  ∀ i < n, ∀ j < n, |a.value i j| ≤ M ∧ (∀ u < d, |a.first u i j| ≤ M) ∧
    ∀ u < d, ∀ v < d, |a.second u v i j| ≤ M

/-- An integer entry budget gives the finite real matrix jet norm budget after casting. -/
theorem NatMatrixJetAbsBound.cast {n d : ℕ} {a : NatMatrixJet ℤ} {M : ℤ}
    (ha : NatMatrixJetAbsBound n d a M) :
    MatrixJetBound (matrixJetOfNat n d (natMatrixJetMap (Int.castRingHom ℝ) a)) (M : ℝ) := by
  intro i j
  refine ⟨?_, fun u => ?_, fun u v => ?_⟩
  · change |(a.value i j : ℝ)| ≤ (M : ℝ)
    exact_mod_cast (ha i i.isLt j j.isLt).1
  · change |(a.first u i j : ℝ)| ≤ (M : ℝ)
    exact_mod_cast (ha i i.isLt j j.isLt).2.1 u u.isLt
  · change |(a.second u v i j : ℝ)| ≤ (M : ℝ)
    exact_mod_cast (ha i i.isLt j j.isLt).2.2 u u.isLt v v.isLt

/-- Real norm bounds on cast integer entries reflect to their integer magnitude bounds. -/
theorem NatMatrixJetAbsBound.of_cast {n d : ℕ} {a : NatMatrixJet ℤ} {M : ℤ}
    (ha : MatrixJetBound (matrixJetOfNat n d (natMatrixJetMap (Int.castRingHom ℝ) a)) (M : ℝ)) :
    NatMatrixJetAbsBound n d a M := by
  intro i hi j hj
  have h := ha ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨?_, fun u hu => ?_, fun u hu v hv => ?_⟩
  · have he := h.1
    change |(a.value i j : ℝ)| ≤ (M : ℝ) at he
    exact_mod_cast he
  · have he := h.2.1 ⟨u, hu⟩
    change |(a.first u i j : ℝ)| ≤ (M : ℝ) at he
    exact_mod_cast he
  · have he := h.2.2 ⟨u, hu⟩ ⟨v, hv⟩
    change |(a.second u v i j : ℝ)| ≤ (M : ℝ) at he
    exact_mod_cast he

/-- Increasing a uniform integer entry budget preserves the bound. -/
theorem NatMatrixJetAbsBound.mono {n d : ℕ} {a : NatMatrixJet ℤ} {M N : ℤ}
    (ha : NatMatrixJetAbsBound n d a M) (hMN : M ≤ N) : NatMatrixJetAbsBound n d a N := by
  intro i hi j hj
  exact ⟨((ha i hi j hj).1).trans hMN,
    fun u hu => ((ha i hi j hj).2.1 u hu).trans hMN,
    fun u hu v hv => ((ha i hi j hj).2.2 u hu v hv).trans hMN⟩

/-- One derivative matrix product costs at most four times the matrix dimension in magnitude. -/
theorem NatMatrixJetAbsBound.mul {n d : ℕ} {a b : NatMatrixJet ℤ} {A B : ℤ}
    (ha : NatMatrixJetAbsBound n d a A) (hb : NatMatrixJetAbsBound n d b B) :
    NatMatrixJetAbsBound n d (natMatrixJetMul n a b) (4 * n * A * B) := by
  apply NatMatrixJetAbsBound.of_cast
  rw [natMatrixJetMap_mul, matrixJetOfNat_mul]
  simpa only [Fintype.card_fin, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
    matrixJetMul_bound ha.cast hb.cast

/-- The constant identity matrix derivative array has integer magnitude bound one. -/
theorem natMatrixJetOne_abs_bound (n d : ℕ) :
    NatMatrixJetAbsBound n d (natMatrixJetOne n) 1 := by
  apply NatMatrixJetAbsBound.of_cast
  rw [natMatrixJetMap_one, matrixJetOfNat_one]
  simpa only [Int.cast_one] using matrixJetOne_bound (ι := Fin d) (n := Fin n) (R := ℝ)

/-- Each finite product step adds at most `B+n+2` binary magnitude bits. -/
theorem natMatrixJetLoop_abs_bound (n d B K : ℕ) (factors : ℕ → NatMatrixJet ℤ)
    (hf : ∀ i < K, NatMatrixJetAbsBound n d (factors i) ((2 : ℤ) ^ B)) :
    NatMatrixJetAbsBound n d (natMatrixJetLoop n factors K) ((2 : ℤ) ^ ((B + n + 2) * K)) := by
  induction K with
  | zero =>
    simpa only [natMatrixJetLoop, loopN_zero, Nat.mul_zero, pow_zero] using
      natMatrixJetOne_abs_bound n d
  | succ K ih =>
    have hhead := hf K (by omega)
    have htail := ih fun i hi => hf i (by omega)
    have hn : (n : ℤ) ≤ (2 : ℤ) ^ n := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self : n < 2 ^ n)
    have hstep : 4 * (n : ℤ) * 2 ^ B ≤ (2 : ℤ) ^ (B + n + 2) := by
      calc
        _ ≤ 4 * (2 : ℤ) ^ n * 2 ^ B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
        _ = _ := by
          rw [pow_add, pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num]
          ring
    have hbudget : 4 * (n : ℤ) * 2 ^ B * 2 ^ ((B + n + 2) * K) ≤
        (2 : ℤ) ^ ((B + n + 2) * (K + 1)) := by
      calc
        _ ≤ (2 : ℤ) ^ (B + n + 2) * 2 ^ ((B + n + 2) * K) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = _ := by rw [Nat.mul_succ, pow_add]; ring
    exact (hhead.mul htail).mono hbudget


/-- A valid component code satisfies the common finite integer entry bound. -/
theorem natJetComponent_abs_bound {n d : ℕ} {a : NatMatrixJet ℤ} {M : ℤ}
    (ha : NatMatrixJetAbsBound n d a M) {c i j : ℕ}
    (hc : c < 1 + d + d * d) (hi : i < n) (hj : j < n) :
    |natJetComponent d a c i j| ≤ M := by
  rcases natJetComponent_cases hc with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
  · exact (ha i hi j hj).1
  · rw [natJetComponent_first a hu]
    exact (ha i hi j hj).2.1 u hu
  · rw [natJetComponent_second a hv]
    exact (ha i hi j hj).2.2 u hu v hv

/-- Every position of the encoded finite state satisfies the common integer entry bound. -/
theorem natJetEntry_abs_bound {n d : ℕ} {a : NatMatrixJet ℤ} {M : ℤ}
    (ha : NatMatrixJetAbsBound n d a M) {q : ℕ} (hq : q < natJetStateLength n d) :
    |natJetEntry n d a q| ≤ M := by
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp only [natJetStateLength, Nat.mul_zero] at hq
    omega
  have hc : q / n / n < 1 + d + d * d := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    apply (Nat.div_lt_iff_lt_mul hn).2
    exact hq
  exact natJetComponent_abs_bound ha hc (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)


/-- Products of binary-bounded common denominators have linear binary-length growth. -/
theorem denominatorProduct_abs_le {B K : ℕ} {denominator : ℕ → ℤ}
    (hd : ∀ i < K, |denominator i| ≤ (2 : ℤ) ^ B) :
    |∏ i ∈ Finset.range K, denominator i| ≤ (2 : ℤ) ^ (B * K) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ Finset.range K, (2 : ℤ) ^ B :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hd i (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]

end DyadicEvaluation
