import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Interfaces
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SphereLift
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Recursion of the roadmap: slices over a value of the first coordinate

The slice `{x 0 = v}` of `ℝ^(k+1)` is identified with `ℝ^k` by `sliceLift v`, whose left inverse is
`sphereProjection` (forget the first coordinate). The slice of the zero set of `p` is the image of
the
zero set of the specialized polynomial `specPoly v p = p(v, ·)`, which has degree at most that of
`p`.
Arcs of the slice lift to arcs of `ℝ^(k+1)` with constant first coordinate `v`.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set

variable {k : ℕ}

/-- The point of the slice `{x 0 = v}` over a point of `ℝ^k`. -/
noncomputable def sliceLift (v : ℝ) (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k +
  1)) :=
  WithLp.toLp 2 (Fin.cons v z.ofLp)

/-- The first coordinate of a lifted slice point is its slice value. -/
@[simp] theorem sliceLift_zero (v : ℝ) (z : EuclideanSpace ℝ (Fin k)) : sliceLift v z 0 = v := by
  simp [sliceLift]

/-- The remaining coordinates of a lifted slice point are unchanged. -/
@[simp] theorem sliceLift_succ (v : ℝ) (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    sliceLift v z i.succ = z i := by
  simp [sliceLift]

/-- Projection is a left inverse to inserting a fixed coordinate. -/
@[simp] theorem sphereProjection_sliceLift (v : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    sphereProjection (sliceLift v z) = z := by
  ext i
  simp [sphereProjection]

/-- Insertion recovers a point with the prescribed first coordinate. -/
theorem sliceLift_sphereProjection {v : ℝ} {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : y 0 = v) :
    sliceLift v (sphereProjection y) = y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [hy]
  · simp [sphereProjection]

/-- Insertion of the fixed coordinate is continuous. -/
theorem continuous_sliceLift (v : ℝ) : Continuous (sliceLift (k := k) v) := by
  unfold sliceLift
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_const
  · simp only [Fin.cons_succ]
    exact PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) j

/-- Deletion of the first coordinate is continuous. -/
theorem continuous_sphereProjection' : Continuous (sphereProjection (k := k)) :=
  lipschitzWith_one_sphereProjection.continuous

/-- An injective continuous map with a continuous left inverse carries components to components. -/
theorem image_componentIn_of_leftInverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) {S : Set X} {x : X} (hx : x ∈ S) :
    f '' connectedComponentIn S x = connectedComponentIn (f '' S) (f x) := by
  refine (hf.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
  intro w hw
  obtain ⟨u, -, rfl⟩ := connectedComponentIn_subset _ _ hw
  refine ⟨u, ?_, rfl⟩
  have := hg.continuousOn.image_connectedComponentIn_subset (mem_image_of_mem f hx) ⟨f u, hw, rfl⟩
  rwa [image_image, hgf, hgf, show (fun x => g (f x)) '' S = S by simp [hgf]] at this

/-- The slice embedding carries a component onto its image component. -/
theorem image_connectedComponentIn_sliceLift (v : ℝ) {S : Set (EuclideanSpace ℝ (Fin k))}
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ S) :
    sliceLift v '' connectedComponentIn S z = connectedComponentIn (sliceLift v '' S) (sliceLift v
      z) :=
  image_componentIn_of_leftInverse (continuous_sliceLift v) continuous_sphereProjection'
    (sphereProjection_sliceLift v) hz

/-- Distinct slice points remain distinct after the embedding. -/
theorem sliceLift_injective (v : ℝ) : Function.Injective (sliceLift (k := k) v) :=
  Function.LeftInverse.injective (sphereProjection_sliceLift v)

/-- The polynomial `p(v, ·)` in the last `k` variables. -/
noncomputable def specPoly (v : ℝ) (p : MvPolynomial (Fin (k + 1)) ℝ) : MvPolynomial (Fin k) ℝ :=
  Polynomial.eval (MvPolynomial.C v) (MvPolynomial.finSuccEquiv ℝ k p)

/-- Evaluate the specialized polynomial by inserting the fixed coordinate. -/
theorem eval_specPoly (v : ℝ) (p : MvPolynomial (Fin (k + 1)) ℝ) (z : Fin k → ℝ) :
    MvPolynomial.eval z (specPoly v p) = MvPolynomial.eval (Fin.cons v z : Fin (k + 1) → ℝ) p := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, specPoly, ← Polynomial.eval₂_hom,
    MvPolynomial.eval_C]

/-- Specializing the first coordinate does not increase the total degree. -/
theorem totalDegree_specPoly_le (v : ℝ) (p : MvPolynomial (Fin (k + 1)) ℝ) :
    (specPoly v p).totalDegree ≤ p.totalDegree := by
  unfold specPoly
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun e he => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [← map_pow, MvPolynomial.totalDegree_C, add_zero]
  have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p e (Polynomial.mem_support_iff.1 he)
  omega

/-- The slice equation is equivalent to membership in the original zero set. -/
theorem sliceLift_mem_algebraicZeroSet {v : ℝ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    {z : EuclideanSpace ℝ (Fin k)} :
    sliceLift v z ∈ algebraicZeroSet p ↔ z ∈ algebraicZeroSet (specPoly v p) := by
  simp only [algebraicZeroSet, mem_ofPred_eq, eval_specPoly]
  rfl

/-- The fixed first-coordinate fiber is the image of the specialized zero set. -/
theorem firstFiber_eq_image (v : ℝ) (p : MvPolynomial (Fin (k + 1)) ℝ) :
    firstFiber (algebraicZeroSet p) v = sliceLift v '' algebraicZeroSet (specPoly v p) := by
  ext y
  constructor
  · rintro ⟨hy, hy0⟩
    refine ⟨sphereProjection y, ?_, sliceLift_sphereProjection hy0⟩
    rw [← sliceLift_mem_algebraicZeroSet, sliceLift_sphereProjection hy0]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    exact ⟨sliceLift_mem_algebraicZeroSet.2 hz, sliceLift_zero v z⟩

/-- Polynomial zero sets are closed in Euclidean coordinates. -/
theorem isClosed_algebraicZeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsClosed (algebraicZeroSet p) :=
  isClosed_eq ((MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 _)) continuous_const

/-- The specialized zero set of a bounded fiber is bounded. -/
theorem isBounded_specPoly {v : ℝ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : Bornology.IsBounded (algebraicZeroSet p)) :
    Bornology.IsBounded (algebraicZeroSet (specPoly v p)) := by
  refine (lipschitzWith_one_sphereProjection.isBounded_image hp).subset ?_
  intro z hz
  exact ⟨sliceLift v z, sliceLift_mem_algebraicZeroSet.2 hz, sphereProjection_sliceLift v z⟩

/-- Raise the degree bound of an arc. -/
def CoordinateArc.weaken {n D D' : ℕ} (h : D ≤ D') (γ : CoordinateArc n D) : CoordinateArc n D'
  where
  lo := γ.lo
  hi := γ.hi
  le := γ.le
  path := γ.path
  continuousOn := γ.continuousOn
  eqn := γ.eqn
  eqn_ne := γ.eqn_ne
  eqn_degree i := ⟨(γ.eqn_degree i).1.trans h, (γ.eqn_degree i).2.trans h⟩
  root := γ.root

/-- Increasing the degree bound preserves the arc image. -/
@[simp]
private theorem CoordinateArc.image_weaken {n D D' : ℕ} (h : D ≤ D') (γ : CoordinateArc n D) :
    (γ.weaken h).image = γ.image := rfl

/-- The arc of the slice over `v` lifted to `ℝ^(k+1)`; its first coordinate solves `Y - v = 0`. -/
noncomputable def liftArc (v : ℝ) {D D' : ℕ} (hD : D ≤ D') (h1 : 1 ≤ D') (γ : CoordinateArc k D) :
    CoordinateArc (k + 1) D' where
  lo := γ.lo
  hi := γ.hi
  le := γ.le
  path t := sliceLift v (γ.path t)
  continuousOn := (continuous_sliceLift v).comp_continuousOn γ.continuousOn
  eqn := (Fin.cons (Polynomial.X - Polynomial.C (Polynomial.C v)) γ.eqn :
    Fin (k + 1) → Polynomial (Polynomial ℝ))
  eqn_ne i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Polynomial.X_sub_C_ne_zero (Polynomial.C v)
    · simpa using γ.eqn_ne j
  eqn_degree i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, map_sub, Polynomial.Bivariate.swap_C_C]
      rw [Polynomial.natDegree_X_sub_C, show Polynomial.Bivariate.swap
        (Polynomial.X : Polynomial (Polynomial ℝ)) = Polynomial.C Polynomial.X from
        Polynomial.Bivariate.swap_Y, ← Polynomial.C_sub, Polynomial.natDegree_C]
      exact ⟨h1, Nat.zero_le _⟩
    · simp only [Fin.cons_succ]
      exact ⟨(γ.eqn_degree j).1.trans hD, (γ.eqn_degree j).2.trans hD⟩
  root t ht i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using γ.root t ht j

/-- The lifted arc image is the slice embedding of the original arc image. -/
theorem image_liftArc (v : ℝ) {D D' : ℕ} (hD : D ≤ D') (h1 : 1 ≤ D') (γ : CoordinateArc k D) :
    (liftArc v hD h1 γ).image = sliceLift v '' γ.image := by
  unfold CoordinateArc.image
  rw [image_image]
  rfl

end RealAlgebraicSets.RoadmapProof
