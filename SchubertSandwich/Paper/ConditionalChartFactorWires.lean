import SchubertSandwich.Paper.ConditionalRationalChartPrimitives
import SchubertSandwich.Paper.ConditionalMatrixWireExpressions
import SchubertSandwich.Paper.ConditionalTargetChartLift

/-! # The rational matrix factors in a chart -/

noncomputable section

namespace Sandwich

open CompactIncidence RationalRotations

local notation "d[" n "]" => (2 * (n * n))

/-- The rational-expression factors of the chart radius. -/
def radialFactors {n : ℕ} (c : TargetChart n) (r : Fin d[n]) :
    ComplexWireExpr c.Free := by
  classical
  exact if h : ∀ f ∈ c.face, r ≠ f.1.val then radialWireExpr ⟨r, h⟩
    else if c.face.any Prod.snd then (.literal 0, .literal 1) else (.literal 1, .literal 0)

private theorem radialFactors_eval {n : ℕ} (c : TargetChart n) (r : Fin d[n])
    (hr : r.val < n * (n - 1)) (x : c.Free → ℝ) :
    ((radialFactors c r).1.eval x, (radialFactors c r).2.eval x) =
      (radialA (c.lift x r), radialU (c.lift x r)) := by
  classical
  simp only [TargetChart.lift, ite_eq_left hr, TargetChart.coordinate, radialFactors]
  split
  · exact radialWireExpr_value _ x
  · cases hface : c.face.any Prod.snd <;> norm_num [hface, RationalWireExpr.eval, radialA, radialU]

private theorem radialFactors_valid {n : ℕ} (c : TargetChart n) (r : Fin d[n])
    (D : Set (c.Free → ℝ)) : (radialFactors c r).Valid D 4 := by
  classical
  unfold radialFactors
  split
  · exact radialWireExpr_valid _ D
  · cases c.face.any Prod.snd <;> simp [ComplexWireExpr.Valid, RationalWireExpr.Valid]

private theorem radialFactors_gates_le {n : ℕ} (c : TargetChart n) (r : Fin d[n]) :
    (radialFactors c r).1.gates ≤ 8 ∧ (radialFactors c r).2.gates ≤ 8 := by
  classical
  unfold radialFactors
  split
  · exact radialWireExpr_gates _
  · cases c.face.any Prod.snd <;> simp [RationalWireExpr.gates]

private theorem angular_free {n : ℕ} (c : TargetChart n) {a : Fin d[n]}
    (ha : ¬ a.val < n * (n - 1)) : ∀ f ∈ c.face, a ≠ f.1.val := by
  rintro f _ rfl
  exact ha f.1.property

/-- The real and imaginary expressions for a free phase coordinate. -/
def chartPhaseExpr {n : ℕ} (c : TargetChart n) (a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) : ComplexWireExpr c.Free :=
  phaseWireExpr (c.negative a) ⟨a, angular_free c ha⟩

/-- The chart's rational phase is exactly the unit polar phase. -/
theorem chartPhaseExpr_eval {n : ℕ} (c : TargetChart n) (a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) (x : c.Free → ℝ) :
    (chartPhaseExpr c a ha).eval x = unitPhase (c.lift x a) := by
  classical
  rw [TargetChart.lift, ite_eq_right ha, TargetChart.coordinate, dite_eq_left (angular_free c ha)]
  let i : c.Free := ⟨a, angular_free c ha⟩
  have h := (phaseWireExpr_value (c.negative a) i x).trans (rationalSemicircle_angle _ _)
  apply Complex.ext
  · exact (Prod.mk.inj h).1.trans (unitPhase_re _).symm
  · exact (Prod.mk.inj h).2.trans (unitPhase_im _).symm

/-- A rational phase uses only short literals and positive denominators. -/
theorem chartPhaseExpr_valid {n : ℕ} (c : TargetChart n) (a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) (D : Set (c.Free → ℝ)) :
    (chartPhaseExpr c a ha).Valid D 4 := phaseWireExpr_valid _ _ _

/-- A rational phase has constant gate cost. -/
theorem chartPhaseExpr_gates_le {n : ℕ} (c : TargetChart n) (a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) :
    (chartPhaseExpr c a ha).1.gates ≤ 10 ∧ (chartPhaseExpr c a ha).2.gates ≤ 10 :=
  phaseWireExpr_gates _ _

/-- The rational expressions of the active adjacent chart block. -/
def localBlock {n : ℕ} (c : TargetChart n) (r a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) : MatrixWireExpr c.Free 2 :=
  let radial := radialFactors c r
  let phase := chartPhaseExpr c a ha
  let cosine := RationalWireExpr.mul radial.2 phase.1
  let sine := RationalWireExpr.mul radial.2 phase.2
  fun i j => if i = j then (radial.1, .literal 0)
    else if i = 0 then (.sub (.literal 0) cosine, sine) else (cosine, sine)

private theorem localBlock_eval {n : ℕ} (c : TargetChart n) (r a : Fin d[n])
    (hr : r.val < n * (n - 1)) (ha : ¬ a.val < n * (n - 1)) (x : c.Free → ℝ) :
    (localBlock c r a ha).eval x = polarRotation (c.lift x r) (c.lift x a) := by
  classical
  have hA := (Prod.mk.inj (radialFactors_eval c r hr x)).1
  have hU := (Prod.mk.inj (radialFactors_eval c r hr x)).2
  have hcos := congrArg Complex.re (chartPhaseExpr_eval c a ha x)
  have hsin := congrArg Complex.im (chartPhaseExpr_eval c a ha x)
  change (chartPhaseExpr c a ha).1.eval x = _ at hcos
  change (chartPhaseExpr c a ha).2.eval x = _ at hsin
  rw [unitPhase_re] at hcos
  rw [unitPhase_im] at hsin
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · have h := congrFun (congrFun (polarRotation_re (c.lift x r) (c.lift x a)) i) j
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [localBlock, MatrixWireExpr.eval, ComplexWireExpr.eval,
      RationalWireExpr.eval, hA, hU, hcos, neg_mul]
  · have h := congrFun (congrFun (polarRotation_im (c.lift x r) (c.lift x a)) i) j
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [localBlock, MatrixWireExpr.eval, ComplexWireExpr.eval,
      RationalWireExpr.eval, hU, hsin]

private theorem localBlock_valid {n : ℕ} (c : TargetChart n) (r a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) (D : Set (c.Free → ℝ)) (i j : Fin 2) :
    (localBlock c r a ha i j).Valid D 4 := by
  have hr := radialFactors_valid c r D
  have ha' := chartPhaseExpr_valid c a ha D
  have hz : (RationalWireExpr.literal 0 : RationalWireExpr c.Free).Valid D 4 := by
    exact (by decide : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4)
  unfold localBlock
  split
  · exact ⟨hr.1, hz⟩
  · split
    · exact ⟨⟨hz, hr.2, ha'.1⟩, hr.2, ha'.2⟩
    · exact ⟨⟨hr.2, ha'.1⟩, hr.2, ha'.2⟩

private theorem localBlock_gates_le {n : ℕ} (c : TargetChart n) (r a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) (i j : Fin 2) : (localBlock c r a ha i j).gates ≤ 64 := by
  obtain ⟨hA, hU⟩ := radialFactors_gates_le c r
  obtain ⟨hcos, hsin⟩ := chartPhaseExpr_gates_le c a ha
  unfold localBlock
  split
  · unfold ComplexWireExpr.gates
    simp only [RationalWireExpr.gates]
    omega
  · split <;> (unfold ComplexWireExpr.gates; simp only [RationalWireExpr.gates]; omega)

/-- The rational adjacent factor in one chart. -/
def chartDiskExpr {n : ℕ} (c : TargetChart n) (label : Fin (n - 1)) (r a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) : MatrixWireExpr c.Free n := fun i j =>
  if (i.val = label.val ∨ i.val = label.val + 1) ∧ (j.val = label.val ∨ j.val = label.val + 1)
  then localBlock c r a ha (if i.val = label.val then 0 else 1) (if j.val = label.val then 0 else 1)
  else ComplexWireExpr.real (if i = j then 1 else 0)

/-- The rational adjacent factor evaluates to the usual embedded polar rotation. -/
theorem chartDiskExpr_eval {n : ℕ} (c : TargetChart n) (label : Fin (n - 1)) (r a : Fin d[n])
    (hr : r.val < n * (n - 1)) (ha : ¬ a.val < n * (n - 1)) (x : c.Free → ℝ) :
    (chartDiskExpr c label r a ha).eval x =
      diskRotation label ((c.lift x r : ℂ) * unitPhase (c.lift x a)) := by
  apply Matrix.ext
  intro i j
  change _ = blockEmbed (adjacentEmbedding label) (polarRotation (c.lift x r) (c.lift x a)) i j
  rw [blockEmbed_adjacent_apply]
  unfold MatrixWireExpr.eval chartDiskExpr
  split
  · exact congrFun (congrFun (localBlock_eval c r a hr ha x) _) _
  · by_cases h : i = j <;> simp [h, ComplexWireExpr.eval_real]

/-- Each factor entry uses bounded-size literals and positive denominators. -/
theorem chartDiskExpr_valid {n : ℕ} (c : TargetChart n) (label : Fin (n - 1)) (r a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) (D : Set (c.Free → ℝ)) (i j : Fin n) :
    (chartDiskExpr c label r a ha i j).Valid D 4 := by
  unfold chartDiskExpr
  split
  · exact localBlock_valid c r a ha D _ _
  · by_cases h : i = j <;>
      simp [h, ComplexWireExpr.real, ComplexWireExpr.Valid, RationalWireExpr.Valid]

/-- Each factor entry takes at most sixty-four real gates. -/
theorem chartDiskExpr_gates_le {n : ℕ} (c : TargetChart n) (label : Fin (n - 1)) (r a : Fin d[n])
    (ha : ¬ a.val < n * (n - 1)) (i j : Fin n) :
    (chartDiskExpr c label r a ha i j).gates ≤ 64 := by
  unfold chartDiskExpr
  split
  · exact localBlock_gates_le c r a ha _ _
  · by_cases h : i = j <;>
      simp [h, ComplexWireExpr.real, ComplexWireExpr.gates, RationalWireExpr.gates]

end Sandwich
