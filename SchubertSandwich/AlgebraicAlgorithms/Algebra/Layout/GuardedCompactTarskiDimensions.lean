import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.GuardedCompactTarskiQuery

/-! # Guarded query workspaces depend only on their size parameters -/

namespace RelativizedClasses

/-- Changing the base register or endpoint column addresses preserves the compact query bank's width
and depth. -/
theorem sturmCompactQueryWordBank_dimensions (S : LayerSchedule) (e q t base₁ base₂ : ℕ)
    (cols₁ cols₂ : ℕ → ℕ → SturmEndpointColumns) :
    (sturmCompactQueryWordBank S e q t base₁ cols₁).width =
      (sturmCompactQueryWordBank S e q t base₂ cols₂).width ∧
    (sturmCompactQueryWordBank S e q t base₁ cols₁).depth =
      (sturmCompactQueryWordBank S e q t base₂ cols₂).depth := by
  let U := sturmDegreeArm e base₁ (cols₁ 0) 0
  let V := sturmDegreeArm e base₂ (cols₂ 0) 0
  let source := bitSource (bitSource S.width).width
  obtain ⟨hWidth, hDepth⟩ := U.schedule_dimensions V rfl source
  constructor
  · rw [sturmCompactQueryWordBank_width S e q t base₁ cols₁,
      sturmCompactQueryWordBank_width S e q t base₂ cols₂,
      sturmQueryWordBank_width S e t base₁ cols₁, sturmQueryWordBank_width S e t base₂ cols₂,
      sturmDegreeDispatch_width (bitSource S.width) e base₁ (cols₁ 0),
      sturmDegreeDispatch_width (bitSource S.width) e base₂ (cols₂ 0)]
    exact congrArg (fun x => max (2 ^ t * (2 ^ (e + e) * x)) (2 ^ t * 2 ^ q)) hWidth
  · rw [sturmCompactQueryWordBank_depth S e q t base₁ cols₁,
      sturmCompactQueryWordBank_depth S e q t base₂ cols₂,
      sturmQueryWordBank_depth S e t base₁ cols₁, sturmQueryWordBank_depth S e t base₂ cols₂,
      sturmDegreeDispatch_depth (bitSource S.width) e base₁ (cols₁ 0),
      sturmDegreeDispatch_depth (bitSource S.width) e base₂ (cols₂ 0)]
    exact congrArg (fun x => S.depth + 1 + ((bitSource S.width).depth + x + (e + e) + 3) + 1) hDepth

/-- The guarded query's width and depth are independent of its base and column addresses. -/
theorem guardedCompactTarskiQuery_dimensions (S : LayerSchedule) (e q base₁ base₂ start₁ start₂ : ℕ)
    (cols₁ cols₂ : ℕ → ℕ → SturmEndpointColumns) :
    (sturmGuardedCompactTarskiQuery S e q base₁ start₁ cols₁).width =
      (sturmGuardedCompactTarskiQuery S e q base₂ start₂ cols₂).width ∧
    (sturmGuardedCompactTarskiQuery S e q base₁ start₁ cols₁).depth =
      (sturmGuardedCompactTarskiQuery S e q base₂ start₂ cols₂).depth := by
  let t := sturmPreprocessKeyExponent e
  let W₁ := sturmCompactQueryWordBank (bitSource S.width) e q t base₁ cols₁
  let W₂ := sturmCompactQueryWordBank (bitSource S.width) e q t base₂ cols₂
  let F₁ := sturmCompactQueryWordFrame S e q t base₁ cols₁
  let F₂ := sturmCompactQueryWordFrame S e q t base₂ cols₂
  let addr := fun j b => j * 2 ^ q + b
  obtain ⟨hWidth, hDepth⟩ := sturmCompactQueryWordBank_dimensions (bitSource S.width) e q t base₁
    base₂ cols₁ cols₂
  have hFWidth : F₁.width = F₂.width :=
    (sturmCompactQueryWordFrame_width S e q t base₁ cols₁).trans
      ((congrArg (· + S.width) hWidth).trans (sturmCompactQueryWordFrame_width S e q t base₂
        cols₂).symm)
  have hFDepth : F₁.depth = F₂.depth :=
    (sturmCompactQueryWordFrame_depth S e q t base₁ cols₁).trans
      ((congrArg (fun n => S.depth + n + 1) hDepth).trans (sturmCompactQueryWordFrame_depth S e q t
        base₂ cols₂).symm)
  unfold sturmGuardedCompactTarskiQuery
  dsimp only
  constructor
  · rw [sturmPreprocessSelect_width F₁ e q (W₁.width + base₁) start₁ addr,
      sturmPreprocessSelect_width F₂ e q (W₂.width + base₂) start₂ addr]
    rw [sturmPreprocessFlags_width (bitSource F₁.width) e (W₁.width + base₁) start₁,
      sturmPreprocessFlags_width (bitSource F₂.width) e (W₂.width + base₂) start₂]
    exact congrArg (fun width =>
      max (max width (2 ^ t * 2 ^ (3 + e)) + width) (2 * (2 ^ q * 2 ^ t))) hFWidth
  · rw [sturmPreprocessSelect_depth F₁ e q (W₁.width + base₁) start₁ addr,
      sturmPreprocessSelect_depth F₂ e q (W₂.width + base₂) start₂ addr]
    exact congrArg (fun depth => depth + e + t + 9) hFDepth

end RelativizedClasses
