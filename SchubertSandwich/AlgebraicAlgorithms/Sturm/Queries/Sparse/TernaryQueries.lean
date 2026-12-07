import SchubertSandwich.PolynomialSystems.Elimination.FiniteOrdinal
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.TernaryQueryMatrix
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.QueryCompression

/-! # Sparse rows of the lexicographic ternary query basis -/

namespace PolynomialSystems

open scoped BigOperators
open Submodule

/-- The radix weight also applies before reducing exponents to ternary digits. -/
def ternaryQueryWeight {m : ℕ} (e : Fin m → ℕ) : ℕ :=
  ∑ i, e i * 3 ^ (m - 1 - i.val)

/-- The base-three weight is additive under coordinatewise addition of exponent vectors. -/
theorem ternaryQueryWeight_add {m : ℕ} (e f : Fin m → ℕ) :
    ternaryQueryWeight (fun i => e i + f i) =
      ternaryQueryWeight e + ternaryQueryWeight f := by
  simp only [ternaryQueryWeight, Nat.add_mul, Finset.sum_add_distrib]

/-- Increasing each exponent can only increase the base-three query weight. -/
theorem ternaryQueryWeight_mono {m : ℕ} {e f : Fin m → ℕ} (h : ∀ i, e i ≤ f i) :
    ternaryQueryWeight e ≤ ternaryQueryWeight f := by
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

/-- The ordinal of a ternary exponent tuple is its base-three weight. -/
theorem ternaryQueryOrdinal_val {m : ℕ} (e : Fin m → Fin 3) :
    ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m).index e).val =
      ternaryQueryWeight (fun i => (e i).val) := by
  induction m with
  | zero =>
    change 0 = _
    simp [ternaryQueryWeight]
  | succ m ih =>
    let tail : Fin m → Fin 3 := fun i => e i.succ
    change ((FiniteOrdinal.tuple (FiniteOrdinal.fin 3) m).index tail).val +
      3 ^ m * (e 0).val = _
    rw [ih tail]
    simp [ternaryQueryWeight, Fin.sum_univ_succ, tail, Nat.add_comm, Nat.mul_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [show m - 1 - i.val = m - (i.val + 1) by omega]

/-- Exponents acting on signs reduce to the trivial, odd, or positive even power. -/
def reduceTernaryExponent (e : ℕ) : Fin 3 :=
  if e = 0 then 0 else if e % 2 = 1 then 1 else 2

/-- Reducing an exponent to its ternary representative never increases it. -/
theorem reduceTernaryExponent_le (e : ℕ) : (reduceTernaryExponent e).val ≤ e := by
  unfold reduceTernaryExponent
  split <;> rename_i h
  · simp [h]
  · split <;> simp_all <;> omega

private theorem reduceTernaryExponent_mod (e : ℕ) :
    (reduceTernaryExponent e).val % 2 = e % 2 := by
  unfold reduceTernaryExponent
  split <;> rename_i h
  · simp [h]
  · split <;> simp_all

private theorem reduceTernaryExponent_eq_zero (e : ℕ) :
    (reduceTernaryExponent e).val = 0 ↔ e = 0 := by
  by_cases h : e = 0
  · simp [reduceTernaryExponent, h]
  · by_cases hp : e % 2 = 1 <;> simp [reduceTernaryExponent, h, hp]

/-- Raising an encoded sign to a power is unchanged by reducing the exponent to its ternary
representative. -/
theorem signedInteger_pow_reduceTernaryExponent (s : SignType) (e : ℕ) :
    (signedInteger s : ℚ) ^ e = (signedInteger s : ℚ) ^ (reduceTernaryExponent e).val := by
  cases s with
  | pos => simp [signedInteger]
  | zero =>
    by_cases h : e = 0
    · simp [h, reduceTernaryExponent, signedInteger]
    · have hr : (reduceTernaryExponent e).val ≠ 0 :=
        fun he => h ((reduceTernaryExponent_eq_zero e).mp he)
      simp [signedInteger, h, hr]
  | neg =>
    have hp (k : ℕ) : (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k % 2) := by
      conv_lhs => rw [← Nat.mod_add_div k 2]
      rw [pow_add, pow_mul]
      norm_num
    have hneg : signedInteger SignType.neg = -1 := by decide
    rw [hneg]
    change (-1 : ℚ) ^ e = (-1 : ℚ) ^ (reduceTernaryExponent e).val
    rw [hp e, hp (reduceTernaryExponent e).val, reduceTernaryExponent_mod]

variable {X : Type*} {m : ℕ}

private def ternaryQueryRow (patterns : X → Fin m → SignType) (e : Fin m → Fin 3) : X → ℚ :=
  fun x => ternaryCharacter e (patterns x)

private def ternaryEarlierRows (patterns : X → Fin m → SignType) (e : Fin m → Fin 3) :
    Set (X → ℚ) :=
  ternaryQueryRow patterns ''
    {v | ternaryQueryWeight (fun i => (v i).val) < ternaryQueryWeight (fun i => (e i).val)}

/-- A lexicographic query is retained if its evaluations increase the prefix row span. -/
def ternaryGreedyKeeps (patterns : X → Fin m → SignType) (e : Fin m → Fin 3) : Prop :=
  ternaryQueryRow patterns e ∉ span ℚ (ternaryEarlierRows patterns e)

private def ternaryRowMultiply (patterns : X → Fin m → SignType) (d : Fin m → ℕ) :
    (X → ℚ) →ₗ[ℚ] (X → ℚ) where
  toFun row x := row x * ∏ i, (signedInteger (patterns x i) : ℚ) ^ d i
  map_add' left right := by funext x; exact add_mul _ _ _
  map_smul' a row := by funext x; exact mul_assoc _ _ _

private theorem ternaryRowMultiply_apply (patterns : X → Fin m → SignType)
    (d : Fin m → ℕ) (v : Fin m → Fin 3) :
    ternaryRowMultiply patterns d (ternaryQueryRow patterns v) =
      ternaryQueryRow patterns (fun i => reduceTernaryExponent ((v i).val + d i)) := by
  funext x
  change (∏ i, (signedInteger (patterns x i) : ℚ) ^ (v i).val) *
      (∏ i, (signedInteger (patterns x i) : ℚ) ^ d i) = _
  unfold ternaryQueryRow ternaryCharacter
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, signedInteger_pow_reduceTernaryExponent]

private theorem reduceTernaryExponent_val (e : Fin 3) : reduceTernaryExponent e.val = e := by
  fin_cases e <;> decide

/-- Lexicographic prefix-rank selection is closed under taking divisors of query monomials. -/
theorem ternaryGreedyKeeps_downward (patterns : X → Fin m → SignType)
    {u e : Fin m → Fin 3} (h : ∀ i, (u i).val ≤ (e i).val)
    (he : ternaryGreedyKeeps patterns e) : ternaryGreedyKeeps patterns u := by
  intro hu
  let d : Fin m → ℕ := fun i => (e i).val - (u i).val
  let L := ternaryRowMultiply patterns d
  have hud : (fun i => (u i).val + d i) = fun i => (e i).val := by
    funext i
    exact Nat.add_sub_of_le (h i)
  have hEarlier : L '' ternaryEarlierRows patterns u ⊆ ternaryEarlierRows patterns e := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change ternaryRowMultiply patterns d (ternaryQueryRow patterns v) ∈ ternaryEarlierRows
      patterns e
    rw [ternaryRowMultiply_apply]
    refine ⟨_, ?_, rfl⟩
    change ternaryQueryWeight (fun i => (reduceTernaryExponent ((v i).val + d i)).val) <
      ternaryQueryWeight (fun i => (e i).val)
    have hle := ternaryQueryWeight_mono (fun i => reduceTernaryExponent_le ((v i).val + d i))
    apply lt_of_le_of_lt hle
    rw [ternaryQueryWeight_add, ← hud, ternaryQueryWeight_add]
    exact Nat.add_lt_add_right hv _
  have hMul : L (ternaryQueryRow patterns u) = ternaryQueryRow patterns e := by
    change ternaryRowMultiply patterns d (ternaryQueryRow patterns u) = _
    rw [ternaryRowMultiply_apply]
    have hexp : (fun i => reduceTernaryExponent ((u i).val + d i)) = e := by
      funext i
      rw [congrFun hud i, reduceTernaryExponent_val]
    rw [hexp]
  have hImage : L (ternaryQueryRow patterns u) ∈ span ℚ (L '' ternaryEarlierRows patterns u) := by
    rw [← Submodule.map_span]
    exact ⟨_, hu, rfl⟩
  rw [hMul] at hImage
  exact he (Submodule.span_mono hEarlier hImage)

end PolynomialSystems
