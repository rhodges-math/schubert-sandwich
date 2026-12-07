import SchubertSandwich.PolynomialSystems.Elimination.LiftedSignComponents
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Sign constraints indexed by the original coordinates and one extra coordinate -/

namespace PolynomialSystems

open MvPolynomial Set

variable {ι : Type*} {n : ℕ}

/-- Place the extra coordinate before the original matrix coordinates. -/
def liftCoordinateEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun := fun o => o.elim 0 Fin.succ
  invFun := Fin.cases none some
  left_inv := by rintro (_ | i) <;> rfl
  right_inv := by intro i; cases i using Fin.cases <;> rfl

/-- Polynomial constraints for the same sign lift in a standard finite coordinate space. -/
noncomputable def finiteLiftedSignTest {K : Type*} [CommRing K] (g : ι → MvPolynomial (Fin n) K)
    (test : LiftedSignTest ι) : MvPolynomial (Fin (n + 1)) K :=
  rename (liftCoordinateEquiv n) (liftedSignTest g test)

/-- The standard coordinate relabeling preserves the coefficient specialization. -/
theorem map_finiteLiftedSignTest {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (g : ι → MvPolynomial (Fin n) K) (test : LiftedSignTest ι) :
    map f (finiteLiftedSignTest g test) = finiteLiftedSignTest (fun i => map f (g i)) test := by
  rw [finiteLiftedSignTest, map_rename, map_liftedSignTest]
  rfl

private theorem finiteLiftedSignTest_eval (g : ι → MvPolynomial (Fin n) ℝ)
    (z : Fin (n + 1) → ℝ) (test : LiftedSignTest ι) :
    aeval z (finiteLiftedSignTest g test) =
      aeval (projectiveLift (z 0) (z ∘ Fin.succ)) (liftedSignTest g test) := by
  rw [finiteLiftedSignTest, aeval_rename]
  have h : z ∘ liftCoordinateEquiv n = projectiveLift (z 0) (z ∘ Fin.succ) := by
    funext j
    cases j <;> rfl
  rw [h]

/-- Lifted weak inequalities have degree at most one more than the input cap. -/
theorem finiteLiftedSignTest_degree_le {K : Type*} [CommRing K] [Nontrivial K]
    (g : ι → MvPolynomial (Fin n) K) {d : ℕ}
    (hG : ∀ i, (g i).totalDegree ≤ d) (test : LiftedSignTest ι) :
    (finiteLiftedSignTest g test).totalDegree ≤ d + 1 := by
  unfold finiteLiftedSignTest
  apply (totalDegree_rename_le _ _).trans
  rcases test with ⟨test, b⟩
  rcases test with _ | ⟨j, i⟩
  · cases b <;> simp only [liftedSignTest, Bool.false_eq_true, ↓reduceIte, totalDegree_neg] <;>
      exact (totalDegree_sub _ _).trans (by simp)
  · let p := rename some (g i)
    have hp : p.totalDegree ≤ d := (totalDegree_rename_le _ _).trans (hG i)
    have hm : (X none * p).totalDegree ≤ d + 1 := by
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right hp 1
    have hsub := (totalDegree_sub (X none * p) 1).trans (max_le hm (by simp))
    have hadd := (totalDegree_add (X none * p) 1).trans (max_le hm (by simp))
    by_cases hj : j = 0
    · cases b <;> simp only [liftedSignTest, hj, Bool.false_eq_true, ↓reduceIte, totalDegree_neg]
      <;>
        exact hp.trans (Nat.le_succ _)
    · by_cases h' : j = 1
      · subst j
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        cases b <;> simp only [liftedSignTest, h10, Bool.false_eq_true, ↓reduceIte,
          totalDegree_neg] <;>
          exact hsub
      · cases b <;> simp only [liftedSignTest, hj, h', Bool.false_eq_true, ↓reduceIte,
        totalDegree_neg] <;>
          exact hadd

/-- Projecting the added coordinate recovers the prescribed sign region. -/
theorem image_finiteLiftedSignFeasible_eq [Fintype ι]
    (g : ι → MvPolynomial (Fin n) ℝ) (s : ι → SignType) :
    (fun z : Fin (n + 1) → ℝ => z ∘ Fin.succ) ''
      polynomialFeasibleSet (finiteLiftedSignTest g) (liftedSignConstraints s) =
      {x : Fin n → ℝ | ∀ i, SignType.sign (aeval x (g i)) = s i} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hw : projectiveLift (z 0) (z ∘ Fin.succ) ∈
        polynomialFeasibleSet (liftedSignTest g) (liftedSignConstraints s) := by
      intro j hj
      rw [← finiteLiftedSignTest_eval]
      exact hz j hj
    exact (image_liftedSignFeasible_eq g s) ▸ mem_image_of_mem _ hw
  · intro hx
    have hw := (image_liftedSignFeasible_eq g s).symm ▸ hx
    obtain ⟨z, hz, hZ⟩ := hw
    let z' : Fin (n + 1) → ℝ := Fin.cases (z none) (fun j => z (some j))
    refine ⟨z', fun j hj => ?_, hZ⟩
    rw [finiteLiftedSignTest_eval]
    have he : projectiveLift (z' 0) (z' ∘ Fin.succ) = z := by funext j; cases j <;> rfl
    rw [he]
    exact hz j hj

/-- A sample from a component of the lifted feasible set projects into the
required connected sign component. -/
theorem image_finiteLiftedSignComponent_subset [Fintype ι]
    (g : ι → MvPolynomial (Fin n) ℝ) (s : ι → SignType) (z : Fin (n + 1) → ℝ)
    (hz : z ∈ polynomialFeasibleSet (finiteLiftedSignTest g) (liftedSignConstraints s)) :
    (fun w : Fin (n + 1) → ℝ => w ∘ Fin.succ) ''
      connectedComponentIn (polynomialFeasibleSet (finiteLiftedSignTest g) (liftedSignConstraints
        s)) z ⊆
      connectedComponentIn {x : Fin n → ℝ | ∀ i, SignType.sign (aeval x (g i)) = s i}
        (z ∘ Fin.succ) := by
  have hc : Continuous (fun w : Fin (n + 1) → ℝ => w ∘ Fin.succ) :=
    continuous_pi fun i => continuous_apply (Fin.succ i)
  have h := hc.continuousOn.image_connectedComponentIn_subset hz
  rwa [image_finiteLiftedSignFeasible_eq] at h

end PolynomialSystems
