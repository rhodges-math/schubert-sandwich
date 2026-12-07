import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import SchubertSandwich.PolynomialSystems.Roadmaps.HomogeneousReduction

/-! # The leading homogeneous part of a determinant -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {σ K : Type*} [CommRing K]

private theorem degree_zero_top {p : MvPolynomial σ K} (hp : p.totalDegree ≤ 0) :
    homogeneousComponent 0 p = p := by
  rw [homogeneousComponent_of_mem
    (isHomogeneous_of_totalDegree_zero σ (Nat.eq_zero_of_le_zero hp)), ite_eq_left rfl]

/-- At the combined degree cap, the homogeneous component of a product
is the product of the corresponding homogeneous components. -/
theorem homogeneousComponent_mul_of_degree_le (p q : MvPolynomial σ K)
    {d e : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    homogeneousComponent (d + e) (p * q) =
      homogeneousComponent d p * homogeneousComponent e q := by
  let pt := homogeneousComponent d p
  let qt := homogeneousComponent e q
  have hleft : homogeneousComponent (d + e) ((p - pt) * q) = 0 := by
    obtain rfl | hd := Nat.eq_zero_or_pos d
    · simp [pt, degree_zero_top hp]
    · apply homogeneousComponent_eq_zero
      exact (totalDegree_mul _ _).trans_lt
        (Nat.add_lt_add_of_lt_of_le (totalDegree_sub_homogeneousComponent_lt p hd hp) hq)
  have hright : homogeneousComponent (d + e) (pt * (q - qt)) = 0 := by
    obtain rfl | he := Nat.eq_zero_or_pos e
    · simp [qt, degree_zero_top hq]
    · apply homogeneousComponent_eq_zero
      exact (totalDegree_mul _ _).trans_lt
        (Nat.add_lt_add_of_le_of_lt (homogeneousComponent_isHomogeneous _ _).totalDegree_le
          (totalDegree_sub_homogeneousComponent_lt q he hq))
  have htop : homogeneousComponent (d + e) (pt * qt) = pt * qt := by
    rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous _ _).mul (homogeneousComponent_isHomogeneous _ _)),
      ite_eq_left rfl]
  rw [show p * q = (pt * qt + pt * (q - qt)) + (p - pt) * q by ring,
    map_add, map_add, htop, hright, hleft, add_zero, add_zero]

private theorem homogeneousComponent_finset_product {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) (d : ℕ) (hdegree : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    homogeneousComponent (s.card * d) (∏ i ∈ s, f i) =
      ∏ i ∈ s, homogeneousComponent d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, add_comm, prod_insert hi, prod_insert hi]
    have h₁ := hdegree i (mem_insert_self _ _)
    have h₂ : (∏ j ∈ s, f j).totalDegree ≤ s.card * d := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ s, d := sum_le_sum fun j hj => hdegree j (mem_insert_of_mem hj)
        _ = _ := by simp
    rw [homogeneousComponent_mul_of_degree_le _ _ h₁ h₂,
      ih (fun j hj => hdegree j (mem_insert_of_mem hj))]

/-- The leading homogeneous determinant is computed by taking the same
degree component in each entry before forming the determinant. -/
theorem homogeneousComponent_det_of_degree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) {d : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    homogeneousComponent (Fintype.card ι * d) A.det =
      (Matrix.of (fun i j => homogeneousComponent d (A i j))).det := by
  classical
  simp only [Matrix.det_apply, Units.smul_def, map_sum, map_zsmul, Matrix.of_apply]
  apply sum_congr rfl
  intro perm _
  congr 1
  simpa only [card_univ] using homogeneousComponent_finset_product univ
    (fun i => A (perm i) i) d (fun i _ => hA (perm i) i)

end PolynomialSystems
