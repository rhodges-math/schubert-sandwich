import SchubertSandwich.DyadicEvaluation.MatrixProducts

/-!
# Matrix derivative arrays with natural-number indices

Natural indices give one uniform type for matrix and derivative dimensions read from an input.
Restricting a natural-index array to finite dimensions recovers ordinary matrix jet products.
-/

namespace DyadicEvaluation

open RationalRotations

/-- A matrix derivative array whose matrix and derivative indices are natural numbers. -/
abbrev NatMatrixJet (R : Type*) := SecondJet ℕ (ℕ → ℕ → R)

/-- Assemble natural-index matrix derivative arrays from their scalar matrix-entry jets. -/
def natMatrixJetOfEntries {R : Type*} (entry : ℕ → ℕ → SecondJet ℕ R) : NatMatrixJet R where
  value i j := (entry i j).value
  first u i j := (entry i j).first u
  second u v i j := (entry i j).second u v

/-- Matrix jet multiplication with summation over the first `n` natural indices. -/
def natMatrixJetMul {R : Type*} [Semiring R] (n : ℕ) (a b : NatMatrixJet R) : NatMatrixJet R where
  value i j := ∑ k ∈ Finset.range n, a.value i k * b.value k j
  first u i j := ∑ k ∈ Finset.range n,
    (a.first u i k * b.value k j + a.value i k * b.first u k j)
  second u v i j := ∑ k ∈ Finset.range n,
    (a.second u v i k * b.value k j + a.first u i k * b.first v k j +
      a.first v i k * b.first u k j + a.value i k * b.second u v k j)

/-- The identity matrix and zero derivative arrays on the first `n` indices. -/
def natMatrixJetOne {R : Type*} [Zero R] [One R] (n : ℕ) : NatMatrixJet R where
  value i j := if i = j ∧ i < n then 1 else 0
  first _ _ _ := 0
  second _ _ _ _ := 0

/-- Restrict natural matrix and derivative indices to their finite dimensions. -/
def matrixJetOfNat {R : Type*} (n d : ℕ) (a : NatMatrixJet R) :
    SecondJet (Fin d) (Matrix (Fin n) (Fin n) R) where
  value i j := a.value i j
  first u i j := a.first u i j
  second u v i j := a.second u v i j

/-- Finite restriction identifies natural-index multiplication with matrix jet multiplication. -/
theorem matrixJetOfNat_mul {R : Type*} [Semiring R] (n d : ℕ) (a b : NatMatrixJet R) :
    matrixJetOfNat n d (natMatrixJetMul n a b) =
      jetMul (matrixJetOfNat n d a) (matrixJetOfNat n d b) := by
  apply SecondJet.ext
  · ext i j
    change (∑ k ∈ Finset.range n, a.value i k * b.value k j) =
      ∑ k : Fin n, a.value i k * b.value k j
    exact (Fin.sum_univ_eq_sum_range (fun k => a.value i k * b.value k j) n).symm
  · intro u
    ext i j
    change (∑ k ∈ Finset.range n,
      (a.first u i k * b.value k j + a.value i k * b.first u k j)) =
        (∑ k : Fin n, a.first u i k * b.value k j) +
          ∑ k : Fin n, a.value i k * b.first u k j
    rw [Fin.sum_univ_eq_sum_range (fun k => a.first u i k * b.value k j) n,
      Fin.sum_univ_eq_sum_range (fun k => a.value i k * b.first u k j) n]
    exact Finset.sum_add_distrib
  · intro u v
    ext i j
    change (∑ k ∈ Finset.range n,
      (a.second u v i k * b.value k j + a.first u i k * b.first v k j +
        a.first v i k * b.first u k j + a.value i k * b.second u v k j)) =
      (∑ k : Fin n, a.second u v i k * b.value k j) +
        (∑ k : Fin n, a.first u i k * b.first v k j) +
        (∑ k : Fin n, a.first v i k * b.first u k j) +
        ∑ k : Fin n, a.value i k * b.second u v k j
    rw [Fin.sum_univ_eq_sum_range (fun k => a.second u v i k * b.value k j) n,
      Fin.sum_univ_eq_sum_range (fun k => a.first u i k * b.first v k j) n,
      Fin.sum_univ_eq_sum_range (fun k => a.first v i k * b.first u k j) n,
      Fin.sum_univ_eq_sum_range (fun k => a.value i k * b.second u v k j) n]
    simp only [Finset.sum_add_distrib]

/-- Finite restriction identifies the natural-index identity with the constant identity jet. -/
theorem matrixJetOfNat_one {R : Type*} [Semiring R] (n d : ℕ) :
    matrixJetOfNat n d (natMatrixJetOne n : NatMatrixJet R) = jetOne := by
  ext u v i j <;>
    simp [matrixJetOfNat, natMatrixJetOne, jetOne, Matrix.one_apply, Fin.ext_iff]

/-- A finite product of natural-index matrix derivative arrays in the written factor order. -/
def natMatrixJetProduct {R : Type*} [Semiring R] (n : ℕ) : List (NatMatrixJet R) → NatMatrixJet R
  | [] => natMatrixJetOne n
  | a :: tail => natMatrixJetMul n a (natMatrixJetProduct n tail)

/-- Restriction of a natural-index product is the corresponding finite matrix jet product. -/
theorem matrixJetOfNat_product {R : Type*} [Semiring R] (n d : ℕ)
    (factors : List (NatMatrixJet R)) :
    matrixJetOfNat n d (natMatrixJetProduct n factors) =
      jetProduct (factors.map (matrixJetOfNat n d)) := by
  induction factors with
  | nil => exact matrixJetOfNat_one n d
  | cons a tail ih =>
    rw [natMatrixJetProduct, matrixJetOfNat_mul, List.map_cons, jetProduct_cons, ih]

end DyadicEvaluation
