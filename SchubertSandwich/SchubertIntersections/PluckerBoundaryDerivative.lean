import SchubertSandwich.SchubertIntersections.MonkBoundaryDifferential
import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # The differential at a simple boundary member of a pencil

The tangent map of the incidence projection on the boundary, together with its
nonzero normal Plücker coefficient, gives an invertible augmented differential.
-/

noncomputable section

namespace SchubertIntersections

open scoped Classical

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A linear map on a product splits into its tangent and normal contributions. -/
theorem boundaryLinearMap_split (B : (E × 𝕜) →L[𝕜] F) (A : E → F)
    (hA : ∀ x, B (x, 0) = A x) (x : E) (s : 𝕜) :
    B (x, s) = A x + s • B (0, 1) := by
  have h : (x, s) = (x, 0) + s • (0, (1 : 𝕜)) := by
    ext <;> simp
  rw [h, map_add, map_smul, hA]

/-- Restricting a boundary family to its zero normal coordinate recovers its tangent derivative. -/
theorem boundaryDerivative_tangent (f : E × 𝕜 → F) (g : E → F) (x : E)
    (B : (E × 𝕜) →L[𝕜] F) (A : E →L[𝕜] F)
    (hf : HasStrictFDerivAt f B (x, 0)) (hg : HasStrictFDerivAt g A x)
    (hzero : ∀ y, f (y, 0) = g y) : ∀ y, B (y, 0) = A y := by
  have hi := (hasStrictFDerivAt_id (𝕜 := 𝕜) x).prodMk
    (hasStrictFDerivAt_const (𝕜 := 𝕜) (0 : 𝕜) x)
  have h := hf.comp x hi
  have heq : (fun y => f (y, 0)) = g := funext hzero
  change HasStrictFDerivAt (fun y => f (y, 0)) _ x at h
  rw [heq] at h
  have hderiv := h.hasFDerivAt.unique hg.hasFDerivAt
  intro y
  exact congrArg (fun L : E →L[𝕜] F => L y) hderiv

/-- A transverse pencil has an invertible strict differential at its zero boundary member. -/
theorem boundaryPencil_hasStrictFDerivAt
    (f : E × 𝕜 → F) (δ ε : E → 𝕜) (x : E)
    (B : (E × 𝕜) →L[𝕜] F) (dδ dε : E →L[𝕜] 𝕜)
    (A : E ≃L[𝕜] F) (hA : ∀ y, B (y, 0) = A y)
    (hf : HasStrictFDerivAt f B (x, 0))
    (hδ : HasStrictFDerivAt δ dδ x) (hε : HasStrictFDerivAt ε dε x)
    (hδx : δ x ≠ 0) :
    HasStrictFDerivAt
      (fun z : (E × 𝕜) × 𝕜 => ((f z.1, δ z.1.1 * z.1.2 + z.2 * ε z.1.1), z.2))
      (monkBoundaryDifferential A (B (0, 1)) 0 (δ x) (ε x) hδx).toContinuousLinearMap
      ((x, 0), 0) := by
  let p : (E × 𝕜) × 𝕜 := ((x, 0), 0)
  have hfst : HasStrictFDerivAt (fun z : (E × 𝕜) × 𝕜 => z.1)
      (ContinuousLinearMap.fst 𝕜 (E × 𝕜) 𝕜) p := hasStrictFDerivAt_fst
  have hx := (hasStrictFDerivAt_fst (𝕜 := 𝕜) (E := E) (F := 𝕜)).comp p hfst
  have hs := (hasStrictFDerivAt_snd (𝕜 := 𝕜) (E := E) (F := 𝕜)).comp p hfst
  have ht : HasStrictFDerivAt (fun z : (E × 𝕜) × 𝕜 => z.2)
      (ContinuousLinearMap.snd 𝕜 (E × 𝕜) 𝕜) p := hasStrictFDerivAt_snd
  have hq := ((hδ.comp p hx).mul hs).add (ht.mul (hε.comp p hx))
  have hall := ((hf.comp p hfst).prodMk hq).prodMk ht
  let D : ((E × 𝕜) × 𝕜) →L[𝕜] ((F × 𝕜) × 𝕜) :=
    ((B.comp (ContinuousLinearMap.fst 𝕜 (E × 𝕜) 𝕜)).prod
      ((δ x • (ContinuousLinearMap.snd 𝕜 E 𝕜).comp
          (ContinuousLinearMap.fst 𝕜 (E × 𝕜) 𝕜) +
        (0 : 𝕜) • dδ.comp ((ContinuousLinearMap.fst 𝕜 E 𝕜).comp
          (ContinuousLinearMap.fst 𝕜 (E × 𝕜) 𝕜))) +
        ((0 : 𝕜) • dε.comp ((ContinuousLinearMap.fst 𝕜 E 𝕜).comp
          (ContinuousLinearMap.fst 𝕜 (E × 𝕜) 𝕜)) +
          ε x • ContinuousLinearMap.snd 𝕜 (E × 𝕜) 𝕜))).prod
      (ContinuousLinearMap.snd 𝕜 (E × 𝕜) 𝕜)
  have hD : HasStrictFDerivAt
      (fun z : (E × 𝕜) × 𝕜 => ((f z.1, δ z.1.1 * z.1.2 + z.2 * ε z.1.1), z.2))
      D ((x, 0), 0) := by
    convert! hall using 1
  have heq : (monkBoundaryDifferential A (B (0, 1)) 0 (δ x) (ε x)
      hδx).toContinuousLinearMap = D := by
    apply DFunLike.ext
    rintro ⟨⟨y, s⟩, t⟩
    change ((A y + s • B (0, 1) + t • (0 : F), δ x * s + ε x * t), t) =
      ((B (y, s), (δ x • s + (0 : 𝕜) • dδ y) +
        ((0 : 𝕜) • dε y + ε x • t)), t)
    apply Prod.ext
    · apply Prod.ext
      · simpa only [smul_zero, add_zero] using
          (boundaryLinearMap_split B A hA y s).symm
      · simp only [smul_eq_mul, zero_mul, add_zero, zero_add]
    · rfl
  rw [heq]
  exact hD

/-- An invertible strict derivative forces the evaluated formal Jacobian to be nonsingular. -/
theorem pencilJacobian_ne_zero {σ : Type*} [Fintype σ]
    (p : σ → MvPolynomial σ ℂ) (x : σ → ℂ) (A : (σ → ℂ) ≃L[ℂ] (σ → ℂ))
    (h : HasStrictFDerivAt (PolynomialSystems.systemEval p) A.toContinuousLinearMap x) :
    (PolynomialSystems.systemJacobian p x).det ≠ 0 := by
  have heq := h.hasFDerivAt.unique
    (PolynomialSystems.system_hasStrictFDerivAt p x).hasFDerivAt
  have hinj : Function.Injective (Matrix.mulVec (PolynomialSystems.systemJacobian p x)) := by
    intro y z hyz
    apply A.injective
    change A.toContinuousLinearMap y = A.toContinuousLinearMap z
    rw [heq]
    exact hyz
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

end SchubertIntersections
