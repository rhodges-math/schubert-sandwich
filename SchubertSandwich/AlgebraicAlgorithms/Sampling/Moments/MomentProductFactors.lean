import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Bank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PaddedMoments

/-! # A single balanced bank for a padded row, matrix power, and column -/

namespace PolynomialSystems.Berkowitz

variable {A : Type*} [Monoid A]

/-- The row and column enclose the copies of the principal tail. -/
def momentFactors (l a c : A) (k j : ℕ) : A :=
  if j = 0 then l else if j ≤ k then a else if j = k + 1 then c else 1

private theorem prod_mapped_range'_constant (f : ℕ → A) (s n : ℕ) (v : A)
    (h : ∀ i ∈ List.range' s n, f i = v) : ((List.range' s n).map f).prod = v ^ n := by
  have he : (List.range' s n).map f = (List.range' s n).map (fun _ => v) :=
    List.map_congr_left h
  rw [he, List.map_const', List.length_range', List.prod_replicate]

/-- Pad to a power of two with identities without changing the moment product. -/
theorem momentFactors_prod (l a c : A) {k W : ℕ} (hW : k + 2 ≤ W) :
    ((List.range W).map (momentFactors l a c k)).prod = l * a ^ k * c := by
  let f := momentFactors l a c k
  have hSplit : List.range W = (([0] ++ List.range' 1 k) ++ [k + 1]) ++ List.range' (k + 2)
    (W - (k + 2)) := by
    rw [List.range_eq_range']
    have h₀ : ([0] : List ℕ) = List.range' 0 1 := rfl
    have h₁ : ([k + 1] : List ℕ) = List.range' (k + 1) 1 := rfl
    have hA : List.range' 0 1 ++ List.range' 1 k = List.range' 0 (k + 1) := by
      simpa only [Nat.zero_add, Nat.add_comm] using List.range'_append_1 (s := 0) (m := 1) (n := k)
    have hB : List.range' 0 (k + 1) ++ List.range' (k + 1) 1 = List.range' 0 (k + 2) := by
      simpa only [Nat.zero_add] using List.range'_append_1 (s := 0) (m := k + 1) (n := 1)
    have hC : List.range' 0 (k + 2) ++ List.range' (k + 2) (W - (k + 2)) = List.range' 0 W := by
      simpa only [Nat.zero_add, Nat.add_sub_of_le hW] using
        List.range'_append_1 (s := 0) (m := k + 2) (n := W - (k + 2))
    rw [h₀, h₁, hA, hB, hC]
  have hMid (j : ℕ) (hj : j ∈ List.range' 1 k) : f j = a := by
    rw [List.mem_range'] at hj
    have hj₀ : j ≠ 0 := by omega
    have hjK : j ≤ k := by omega
    simp only [f, momentFactors, ite_eq_right hj₀, ite_eq_left hjK]
  have hEnd (j : ℕ) (hj : j ∈ List.range' (k + 2) (W - (k + 2))) : f j = 1 := by
    rw [List.mem_range'] at hj
    have hj₀ : j ≠ 0 := by omega
    have hjK : ¬j ≤ k := by omega
    have hj₁ : j ≠ k + 1 := by omega
    simp only [f, momentFactors, ite_eq_right hj₀, ite_eq_right hjK, ite_eq_right hj₁]
  rw [hSplit]
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [prod_mapped_range'_constant f 1 k a hMid, prod_mapped_range'_constant f _ _ 1 hEnd,
    one_pow, mul_one]
  have hC : f (k + 1) = c := by simp [f, momentFactors, show ¬k + 1 ≤ k by omega]
  change f 0 * a ^ k * f (k + 1) = _
  rw [show f 0 = l from rfl, hC]

end PolynomialSystems.Berkowitz
