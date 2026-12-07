import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetWords

/-!
# Uniform matrix derivative multiplication

Value components use one scalar product, first derivatives use two, and mixed second
derivatives use four. The component-code list selects exactly these product-rule terms.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming

/-- The component-code pairs in the value, first, or second matrix product rule. -/
def natJetMulTerms (d c : ℕ) : List (ℕ × ℕ) :=
  if c = 0 then [(0, 0)]
  else if c ≤ d then [(c, 0), (0, c)]
  else
    let u := (c - (d + 1)) / d
    let v := (c - (d + 1)) % d
    [(c, 0), (u + 1, v + 1), (v + 1, u + 1), (0, c)]

/-- A matrix value product has one component-code pair. -/
theorem natJetMulTerms_value (d : ℕ) : natJetMulTerms d 0 = [(0, 0)] := rfl

/-- A first derivative product has its two ordered product-rule pairs. -/
theorem natJetMulTerms_first {d u : ℕ} (hu : u < d) :
    natJetMulTerms d (u + 1) = [(u + 1, 0), (0, u + 1)] := by
  simp only [natJetMulTerms, show u + 1 ≠ 0 by omega, show u + 1 ≤ d by omega, ↓reduceIte]

/-- A second derivative product has its four ordered product-rule pairs. -/
theorem natJetMulTerms_second {d u v : ℕ} (hv : v < d) :
    natJetMulTerms d (1 + d + rowMajorIndex u v d) =
      [(1 + d + rowMajorIndex u v d, 0), (u + 1, v + 1), (v + 1, u + 1),
        (0, 1 + d + rowMajorIndex u v d)] := by
  simp only [natJetMulTerms, show 1 + d + rowMajorIndex u v d ≠ 0 by omega,
    show ¬1 + d + rowMajorIndex u v d ≤ d by omega, ↓reduceIte,
    show 1 + d + rowMajorIndex u v d - (d + 1) = rowMajorIndex u v d by omega,
    rowMajorIndex_div _ hv, rowMajorIndex_mod _ hv]

/-- Every component code used by a valid product-rule component lies in the finite state. -/
theorem natJetMulTerms_lt {d c : ℕ} (hc : c < 1 + d + d * d) :
    ∀ t ∈ natJetMulTerms d c, t.1 < 1 + d + d * d ∧ t.2 < 1 + d + d * d := by
  rcases natJetComponent_cases hc with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
  · intro t ht
    rw [natJetMulTerms_value] at ht
    simp only [List.mem_singleton] at ht
    subst t
    constructor <;> omega
  · intro t ht
    rw [natJetMulTerms_first hu] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> constructor <;> omega
  · intro t ht
    rw [natJetMulTerms_second hv] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> constructor <;> omega

/-- The selected component-code sum is exactly the matrix derivative product rule. -/
theorem natJetComponent_mul (n d : ℕ) (a b : NatMatrixJet ℤ) {c i j : ℕ}
    (hc : c < 1 + d + d * d) :
    natJetComponent d (natMatrixJetMul n a b) c i j =
      ∑ k ∈ Finset.range n, ((natJetMulTerms d c).map fun t =>
        natJetComponent d a t.1 i k * natJetComponent d b t.2 k j).sum := by
  rcases natJetComponent_cases hc with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
  · simp only [natJetComponent_value, natJetMulTerms_value, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, natMatrixJetMul]
  · rw [natJetComponent_first _ hu, natJetMulTerms_first hu]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      natJetComponent_value, natJetComponent_first a hu, natJetComponent_first b hu,
      natMatrixJetMul]
  · rw [natJetComponent_second _ hv, natJetMulTerms_second hv]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      natJetComponent_value, natJetComponent_first a hu, natJetComponent_first b hu,
      natJetComponent_first a hv, natJetComponent_first b hv,
      natJetComponent_second a hv, natJetComponent_second b hv, natMatrixJetMul]
    congr 1
    funext k
    ring

/-- A word program for any value or derivative component of a finite matrix jet product. -/
def natJetMulComponentWord (W n d : ℕ) (x y : List Bool) (c i j : ℕ) : List Bool :=
  natJetProductSum W n x y (natJetMulTerms d c) i j

/-- Every product-rule component word has the common fixed width. -/
theorem length_natJetMulComponentWord (W n d : ℕ) (x y : List Bool) (c i j : ℕ) :
    (natJetMulComponentWord W n d x y c i j).length = W := length_natJetProductSum _ _ _ _ _ _ _

/-- On encoded states, the uniform component program computes the exact integer product word. -/
theorem natJetMulComponentWord_eq (W n d : ℕ) (a b : NatMatrixJet ℤ) {c i j : ℕ}
    (hc : c < 1 + d + d * d) (hi : i < n) (hj : j < n) :
    natJetMulComponentWord W n d (natJetStr W n d a) (natJetStr W n d b) c i j =
      word W (natJetComponent d (natMatrixJetMul n a b) c i j) := by
  rw [natJetMulComponentWord, natJetProductSum_eq W n _ _ _ (natJetComponent d a)
    (natJetComponent d b) i j, ← natJetComponent_mul n d a b hc]
  · intro k hk t ht
    exact natJetStr_read_component W n d a ((natJetMulTerms_lt hc) t ht).1 hi hk
  · intro k hk t ht
    exact natJetStr_read_component W n d b ((natJetMulTerms_lt hc) t ht).2 hk hj

end DyadicEvaluation
