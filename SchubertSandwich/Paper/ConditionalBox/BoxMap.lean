import SchubertSandwich.Paper.ConditionalTargetChartLift

/-! # Full sign boxes and their radial face restrictions -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The first block consists of radii in `[0,1]`. The remaining coordinates
are the sign-chart parameters in `[-1,1]`. -/
def targetBoxDomain (n : ℕ) : Set (Fin d[n] → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (if i.val < n * (n - 1) then 0 else -1) 1}

/-- On the full box, keep every radius and lift the chosen angular coordinate. -/
def targetBoxLift {n : ℕ} (negative : Fin d[n] → Bool) (x : Fin d[n] → ℝ) : Fin d[n] → ℝ :=
  fun i => if i.val < n * (n - 1) then x i else rationalSemicircleAngle (negative i) (x i)

/-- Evaluate the signed product chart using the real angle lift. -/
def targetBoxMap {n : ℕ} (negative : Fin d[n] → Bool) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) : (Fin d[n] → ℝ) → Fin d[n] → ℝ :=
  schubertCoords u v w bal ∘ targetBoxLift (n := n) negative

/-- The selected chart is the full sign-box map after inserting its fixed radius. -/
theorem TargetChart.map_eq_boxMap {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (x : c.Free → ℝ) :
    c.map u v w bal x = targetBoxMap (n := n) c.negative u v w bal (c.coordinate x) := rfl

/-- Inserting the fixed endpoint places a chart point in the full sign box. -/
theorem TargetChart.coordinate_mem_box {n : ℕ} (c : TargetChart n)
    {x : c.Free → ℝ} (hx : x ∈ c.domain) : c.coordinate x ∈ targetBoxDomain n := by
  classical
  intro i
  by_cases h : ∀ face ∈ c.face, i ≠ face.1.val
  · rw [TargetChart.coordinate, dite_eq_left h]
    exact hx ⟨i, h⟩
  · rw [TargetChart.coordinate, dite_eq_right h]
    split <;> split <;> norm_num

/-- The fixed radial coordinate of a face is the designated endpoint. -/
theorem TargetChart.coordinate_on_face {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ)
    {face} (hface : c.face = some face) :
    c.coordinate x face.1.val = if face.2 then 1 else 0 := by
  classical
  have hn : ¬ (∀ f ∈ c.face, face.1.val ≠ f.1.val) := fun h => h face (by simp [hface]) rfl
  rw [TargetChart.coordinate, dite_eq_right hn, hface]
  rfl

/-- The sign-box map is differentiable on its real coordinate extension. -/
theorem targetBoxMap_differentiable {n : ℕ} (negative : Fin d[n] → Bool)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v) :
    Differentiable ℝ (targetBoxMap (n := n) negative u v w bal) := by
  have hLift : Differentiable ℝ (targetBoxLift (n := n) negative) := by
    apply differentiable_pi.mpr
    intro i
    let p : (Fin d[n] → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : Differentiable ℝ (fun x : Fin d[n] → ℝ => x i) := p.differentiable
    by_cases hi : i.val < n * (n - 1)
    · simpa only [targetBoxLift, ite_eq_left hi] using hp
    · have ha : Differentiable ℝ (rationalSemicircleAngle (negative i)) :=
        (Real.differentiable_arctan.div_const Real.pi).add_const _
      simpa only [targetBoxLift, ite_eq_right hi, Function.comp_def] using ha.comp hp
  exact ((contDiff_schubertCoords 1 u v w bal).differentiable (by norm_num)).comp hLift

private def chartCoordinateLinear {n : ℕ} (c : TargetChart n) :
    (c.Free → ℝ) →L[ℝ] (Fin d[n] → ℝ) := by
  classical
  exact ContinuousLinearMap.pi fun i =>
    if h : ∀ face ∈ c.face, i ≠ face.1.val then ContinuousLinearMap.proj ⟨i, h⟩ else 0

private theorem chartCoordinate_hasFDerivAt {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ) :
    HasFDerivAt c.coordinate (chartCoordinateLinear c) x := by
  classical
  apply hasFDerivAt_pi.mpr
  intro i
  change HasFDerivAt (fun y : c.Free → ℝ => c.coordinate y i) _ x
  by_cases h : ∀ face ∈ c.face, i ≠ face.1.val
  · let j : c.Free := ⟨i, h⟩
    have hp : HasFDerivAt (fun y : c.Free → ℝ => y j) (ContinuousLinearMap.proj j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : c.Free => ℝ) j).hasFDerivAt
    simpa only [TargetChart.coordinate, dite_eq_left h, j] using hp
  · simp only [TargetChart.coordinate, dite_eq_right h]
    exact hasFDerivAt_const _ _

private theorem chartCoordinateLinear_single {n : ℕ} (c : TargetChart n)
    [DecidableEq c.Free] (j : c.Free) :
    chartCoordinateLinear c (Pi.single j 1) = Pi.single j.val 1 := by
  classical
  funext i
  rw [chartCoordinateLinear, ContinuousLinearMap.pi_apply]
  by_cases h : ∀ face ∈ c.face, i ≠ face.1.val
  · rw [dite_eq_left h, ContinuousLinearMap.proj_apply]
    by_cases he : i = j.val
    · subst i
      simp
    · have hne : (⟨i, h⟩ : c.Free) ≠ j := fun he' => he (congrArg Subtype.val he')
      simp only [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne he]
  · have he : i ≠ j.val := fun he => h (he.symm ▸ j.property)
    simp only [dite_eq_right h, zero_apply, Pi.single_eq_of_ne he]

/-- A free derivative column of the restricted chart is the same column of the
full box derivative at the point with the fixed coordinate inserted. -/
theorem TargetChart.map_derivative_eq_boxMap {n : ℕ} (c : TargetChart n) [DecidableEq c.Free]
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (x : c.Free → ℝ) (j : c.Free) :
    fderiv ℝ (c.map u v w bal) x (Pi.single j 1) =
      fderiv ℝ (targetBoxMap (n := n) c.negative u v w bal) (c.coordinate x)
        (Pi.single j.val 1) := by
  have he : c.map u v w bal =
      targetBoxMap (n := n) c.negative u v w bal ∘ c.coordinate :=
    funext (c.map_eq_boxMap u v w bal)
  rw [he, (((targetBoxMap_differentiable c.negative u v w bal) (c.coordinate x)).hasFDerivAt.comp x
    (chartCoordinate_hasFDerivAt c x)).fderiv, ContinuousLinearMap.comp_apply,
    chartCoordinateLinear_single]

end Sandwich
