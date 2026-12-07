import SchubertSandwich.RationalRotations.JetCalculus

/-!
# Linear maps and derivative arrays

Continuous linear maps commute with directional derivative arrays. Linear changes of the source
map the direction vectors, while linear maps of the target act on every recorded component.
-/

namespace RationalRotations

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Evaluating a variable continuous linear map at a constant commutes with its derivative. -/
theorem fderiv_eval_const_apply {c : E → F →L[ℝ] G} {x : E}
    (hc : DifferentiableAt ℝ c x) (v : F) (w : E) :
    fderiv ℝ (fun y => c y v) x w = fderiv ℝ c x w v := by
  rw [fderiv_clm_apply hc (differentiableAt_const v)]
  simp

/-- A continuous linear target map acts on the evaluated Fréchet derivative. -/
theorem fderiv_linear_comp_apply (L : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y => L (f y)) x v = L (fderiv ℝ f x v) := by
  have h := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact congrArg (fun A : E →L[ℝ] G => A v) h

/-- A continuous linear target map commutes with the full second Fréchet derivative. -/
theorem secondFDeriv_linear_comp_apply (L : F →L[ℝ] G) {f : E → F}
    (hf : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (f y))) x v w =
      L (fderiv ℝ (fderiv ℝ f) x v w) := by
  have hcomp : ContDiff ℝ 2 (fun y => L (f y)) := L.contDiff.comp hf
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hdcomp := ((hcomp.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [← fderiv_eval_const_apply hdcomp w v]
  have hfun : (fun y => fderiv ℝ (fun z => L (f z)) y w) =
      fun y => L (fderiv ℝ f y w) := by
    funext y
    exact fderiv_linear_comp_apply L (hf.differentiable (by norm_num) y) w
  rw [hfun, fderiv_linear_comp_apply L (hd.clm_apply (differentiableAt_const w)) v,
    fderiv_eval_const_apply hd w v]

/-- A continuous linear source map acts on the direction of an evaluated Fréchet derivative. -/
theorem fderiv_comp_linear_apply (L : G →L[ℝ] E) {f : E → F} {x : G}
    (hf : DifferentiableAt ℝ f (L x)) (v : G) :
    fderiv ℝ (fun y => f (L y)) x v = fderiv ℝ f (L x) (L v) := by
  have h := (hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  exact congrArg (fun A : G →L[ℝ] F => A v) h

/-- A continuous linear source map acts on both directions of the full second derivative. -/
theorem secondFDeriv_comp_linear_apply (L : G →L[ℝ] E) {f : E → F}
    (hf : ContDiff ℝ 2 f) (x v w : G) :
    fderiv ℝ (fderiv ℝ (fun y => f (L y))) x v w =
      fderiv ℝ (fderiv ℝ f) (L x) (L v) (L w) := by
  have hcomp : ContDiff ℝ 2 (fun y => f (L y)) := hf.comp L.contDiff
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) (L x)
  have hdcomp := ((hcomp.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [← fderiv_eval_const_apply hdcomp w v]
  have hfun : (fun y => fderiv ℝ (fun z => f (L z)) y w) =
      fun y => fderiv ℝ f (L y) (L w) := by
    funext y
    exact fderiv_comp_linear_apply L (hf.differentiable (by norm_num) (L y)) w
  rw [hfun, fderiv_comp_linear_apply L (hd.clm_apply (differentiableAt_const (L w))) v,
    fderiv_eval_const_apply hd (L w) (L v)]

/-- Applying a continuous linear target map acts componentwise on the second jet. -/
theorem secondJet_linear_comp (directions : ι → E) (L : F →L[ℝ] G) {f : E → F}
    (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (fderiv ℝ f)) (x : E) :
    secondJet directions (fun y => L (f y)) x = (secondJet directions f x).map L := by
  apply SecondJet.ext
  · rfl
  · intro i
    exact fderiv_linear_comp_apply L (hf x) (directions i)
  · intro i j
    have hfirst : (fun y => fderiv ℝ (fun z => L (f z)) y (directions i)) =
        fun y => L (fderiv ℝ f y (directions i)) := by
      funext y
      exact fderiv_linear_comp_apply L (hf y) (directions i)
    have hdf : Differentiable ℝ (fun y => fderiv ℝ f y (directions i)) :=
      hf₂.clm_apply (differentiable_const _)
    change fderiv ℝ (fun y => fderiv ℝ (fun z => L (f z)) y (directions i)) x
      (directions j) = _
    rw [hfirst]
    exact fderiv_linear_comp_apply L (hdf x) (directions j)

/-- A continuous linear source map transforms every direction in the second jet. -/
theorem secondJet_comp_linear (directions : ι → G) (L : G →L[ℝ] E) {f : E → F}
    (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (fderiv ℝ f)) (x : G) :
    secondJet directions (fun y => f (L y)) x =
      secondJet (fun i => L (directions i)) f (L x) := by
  apply SecondJet.ext
  · rfl
  · intro i
    exact fderiv_comp_linear_apply L (hf (L x)) (directions i)
  · intro i j
    have hfirst : (fun y => fderiv ℝ (fun z => f (L z)) y (directions i)) =
        fun y => fderiv ℝ f (L y) (L (directions i)) := by
      funext y
      exact fderiv_comp_linear_apply L (hf (L y)) (directions i)
    have hdf : Differentiable ℝ (fun y => fderiv ℝ f y (L (directions i))) :=
      hf₂.clm_apply (differentiable_const _)
    change fderiv ℝ (fun y => fderiv ℝ (fun z => f (L z)) y (directions i)) x
      (directions j) = _
    rw [hfirst]
    exact fderiv_comp_linear_apply L (hdf (L x)) (directions j)

end RationalRotations
