import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Stabilization of polynomial quotient truncations

If successive total-degree truncations have the same image in a polynomial quotient,
that image is the whole quotient. Multiplication by a variable preserves the stable image,
so polynomial induction supplies every class.
-/

namespace PolynomialSystems

variable {K σ : Type*} [Field K]

/-- A stable total-degree truncation spans the entire polynomial quotient. -/
theorem quotient_truncation_eq_top (I : Ideal (MvPolynomial σ K)) (m : ℕ)
    (hstabilized :
      (MvPolynomial.restrictTotalDegree σ K (m + 1)).map
          (Ideal.Quotient.mkₐ K I).toLinearMap ≤
        (MvPolynomial.restrictTotalDegree σ K m).map
          (Ideal.Quotient.mkₐ K I).toLinearMap) :
    (MvPolynomial.restrictTotalDegree σ K m).map
      (Ideal.Quotient.mkₐ K I).toLinearMap = ⊤ := by
  let projection := Ideal.Quotient.mkₐ K I
  let stage := (MvPolynomial.restrictTotalDegree σ K m).map projection.toLinearMap
  have hbound (p : MvPolynomial σ K) (hp : p.totalDegree ≤ m + 1) :
      projection p ∈ stage := by
    apply hstabilized
    refine ⟨p, ?_, rfl⟩
    exact (MvPolynomial.mem_restrictTotalDegree σ (m + 1) p).mpr hp
  have hall (p : MvPolynomial σ K) : projection p ∈ stage := by
    induction p using MvPolynomial.induction_on with
    | C a =>
        apply hbound
        rw [MvPolynomial.totalDegree_C]
        exact Nat.zero_le _
    | add p q hp hq =>
        rw [map_add]
        exact stage.add_mem hp hq
    | mul_X p i hp =>
        obtain ⟨q, hq, hqp⟩ := hp
        change projection q = projection p at hqp
        have hqdegree : q.totalDegree ≤ m := by
          exact (MvPolynomial.mem_restrictTotalDegree σ m q).mp hq
        have hproduct : (q * MvPolynomial.X i).totalDegree ≤ m + 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans
            (by simpa only [MvPolynomial.totalDegree_X] using Nat.add_le_add_right hqdegree 1)
        simpa only [map_mul, hqp] using hbound (q * MvPolynomial.X i) hproduct
  apply top_unique
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hall p


end PolynomialSystems
