import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetLoop
import Mathlib.Algebra.BigOperators.Field

/-!
# Scalar maps and common denominators in matrix jet loops

Ring homomorphisms commute with the finite matrix product rule. Dividing each factor array by
its scalar denominator therefore divides the accumulated integer array by their product.
-/

namespace DyadicEvaluation

open LinearProgramming

/-- Apply one scalar map to every natural-index matrix derivative entry. -/
def natMatrixJetMap {R S : Type*} (f : R → S) (a : NatMatrixJet R) : NatMatrixJet S where
  value i j := f (a.value i j)
  first u i j := f (a.first u i j)
  second u v i j := f (a.second u v i j)

/-- Component selection commutes with a scalar map on the matrix derivative array. -/
theorem natJetComponent_map {R S : Type*} (f : R → S) (d : ℕ) (a : NatMatrixJet R)
    (c i j : ℕ) :
    natJetComponent d (natMatrixJetMap f a) c i j = f (natJetComponent d a c i j) := by
  unfold natJetComponent
  split_ifs <;> rfl

/-- Row-major state entry selection commutes with a scalar map. -/
theorem natJetEntry_map {R S : Type*} (f : R → S) (n d : ℕ) (a : NatMatrixJet R) (q : ℕ) :
    natJetEntry n d (natMatrixJetMap f a) q = f (natJetEntry n d a q) :=
  natJetComponent_map f d a _ _ _

/-- A ring homomorphism preserves finite natural-index matrix derivative multiplication. -/
theorem natMatrixJetMap_mul {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) (a b : NatMatrixJet R) :
    natMatrixJetMap f (natMatrixJetMul n a b) =
      natMatrixJetMul n (natMatrixJetMap f a) (natMatrixJetMap f b) := by
  ext u v i j <;> simp only [natMatrixJetMap, natMatrixJetMul, map_sum, map_add, map_mul]

/-- A ring homomorphism preserves the constant finite identity matrix derivative array. -/
theorem natMatrixJetMap_one {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    natMatrixJetMap f (natMatrixJetOne n : NatMatrixJet R) = natMatrixJetOne n := by
  ext u v i j <;> simp [natMatrixJetMap, natMatrixJetOne]

/-- A ring homomorphism commutes with every step of a matrix derivative product loop. -/
theorem natMatrixJetMap_loop {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) (factors : ℕ → NatMatrixJet R) (K : ℕ) :
    natMatrixJetMap f (natMatrixJetLoop n factors K) =
      natMatrixJetLoop n (fun i => natMatrixJetMap f (factors i)) K := by
  induction K with
  | zero => exact natMatrixJetMap_one f n
  | succ K ih =>
    change natMatrixJetMap f (natMatrixJetMul n (factors K) (natMatrixJetLoop n factors K)) = _
    rw [natMatrixJetMap_mul, ih]
    rfl

/-- Divide an integer numerator array by one common integer denominator. -/
def natMatrixJetQuotient (a : NatMatrixJet ℤ) (d : ℤ) : NatMatrixJet ℚ :=
  natMatrixJetMap (fun x : ℤ => (x : ℚ) / (d : ℚ)) a

/-- Selecting a rational common-denominator entry gives the quotient of the selected integers. -/
theorem natJetEntry_quotient (n d : ℕ) (a : NatMatrixJet ℤ) (denominator : ℤ) (q : ℕ) :
    natJetEntry n d (natMatrixJetQuotient a denominator) q =
      ((natJetEntry n d a q : ℤ) : ℚ) / denominator := natJetEntry_map _ n d a q

/-- Multiplying integer arrays multiplies their scalar common denominators. -/
theorem natMatrixJetQuotient_mul (n : ℕ) (a b : NatMatrixJet ℤ) (d e : ℤ) :
    natMatrixJetQuotient (natMatrixJetMul n a b) (d * e) =
      natMatrixJetMul n (natMatrixJetQuotient a d) (natMatrixJetQuotient b e) := by
  ext u v i j <;>
    simp only [natMatrixJetQuotient, natMatrixJetMap, natMatrixJetMul, Int.cast_sum,
      Int.cast_add, Int.cast_mul, Finset.sum_div, add_div, div_mul_div_comm]

/-- The identity numerator array with denominator one is the rational identity derivative array. -/
theorem natMatrixJetQuotient_one (n : ℕ) :
    natMatrixJetQuotient (natMatrixJetOne n) 1 = (natMatrixJetOne n : NatMatrixJet ℚ) := by
  ext u v i j <;> simp [natMatrixJetQuotient, natMatrixJetMap, natMatrixJetOne]

/-- The product of common denominators clears every derivative order in a finite matrix loop. -/
theorem natMatrixJetQuotient_loop (n : ℕ) (factors : ℕ → NatMatrixJet ℤ)
    (denominator : ℕ → ℤ) (K : ℕ) :
    natMatrixJetQuotient (natMatrixJetLoop n factors K)
      (∏ i ∈ Finset.range K, denominator i) =
        natMatrixJetLoop n (fun i => natMatrixJetQuotient (factors i) (denominator i)) K := by
  induction K with
  | zero => exact natMatrixJetQuotient_one n
  | succ K ih =>
    change natMatrixJetQuotient
      (natMatrixJetMul n (factors K) (natMatrixJetLoop n factors K)) _ = _
    rw [Finset.prod_range_succ,
      mul_comm (∏ i ∈ Finset.range K, denominator i) (denominator K),
      natMatrixJetQuotient_mul, ih]
    rfl

end DyadicEvaluation
