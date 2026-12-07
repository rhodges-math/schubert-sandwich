import SchubertSandwich.SchubertIntersections.CellIncidenceTopology

/-! # Incidence coordinates in continuously parametrized flag charts -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Topology

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ

/-- The flag of a chosen invertible frame. -/
def frameFlag (g : Frame n) : CoordinateFlag ℂ n :=
  matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)

private theorem frameFlag_transport {a b g : Frame n}
    (h : ((a⁻¹ * g * b : Frame n) : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular) :
    flagTransport n (g⁻¹, frameFlag a) = frameFlag b :=
  (matrixFlag_units_inv_transport_eq_iff g a b).mpr h

variable {X Y Z : Type*}

/-- Three chart coordinates and two invertible upper factors. -/
abbrev FramedIncidenceProduct (n : ℕ) (X Y Z : Type*) :=
  X × Y × Z × UpperUnits n ℂ × UpperUnits n ℂ

private abbrev frameIncidence (a : X → Frame n) (b : Y → Frame n) (c : Z → Frame n) :=
  threeFlagIncidence (Set.range (frameFlag ∘ a)) (Set.range (frameFlag ∘ b))
    (Set.range (frameFlag ∘ c))

/-- Vary the three framed flags and use the two free upper factors to translate them. -/
def framedIncidencePoint (a : X → Frame n) (b : Y → Frame n) (c : Z → Frame n)
    (d : FramedIncidenceProduct n X Y Z) : frameIncidence a b c := by
  let A := a d.1
  let B := b d.2.1
  let C := c d.2.2.1
  let g := A * d.2.2.2.1.val * B⁻¹
  let h := A * d.2.2.2.2.val * C⁻¹
  have hb : ((A⁻¹ * g * B : Frame n) : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular := by
    simpa only [g, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using d.2.2.2.1.prop
  have hc : ((A⁻¹ * h * C : Frame n) : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular := by
    simpa only [h, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using d.2.2.2.2.prop
  exact ⟨(frameFlag A, (g, h)), ⟨d.1, rfl⟩, ⟨d.2.1, (frameFlag_transport hb).symm⟩,
    ⟨d.2.2.1, (frameFlag_transport hc).symm⟩⟩

/-- The second flag is the flag of the second chosen frame. -/
theorem framedIncidencePoint_second (a : X → Frame n) (b : Y → Frame n) (c : Z → Frame n)
    (d : FramedIncidenceProduct n X Y Z) :
    inverseTranslateSecond n (framedIncidencePoint a b c d).val = frameFlag (b d.2.1) := by
  change flagTransport n
    ((a d.1 * d.2.2.2.1.val * (b d.2.1)⁻¹)⁻¹, frameFlag (a d.1)) = _
  apply frameFlag_transport
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using d.2.2.2.1.prop

/-- The third flag is the flag of the third chosen frame. -/
theorem framedIncidencePoint_third (a : X → Frame n) (b : Y → Frame n) (c : Z → Frame n)
    (d : FramedIncidenceProduct n X Y Z) :
    inverseTranslateThird n (framedIncidencePoint a b c d).val = frameFlag (c d.2.2.1) := by
  change flagTransport n
    ((a d.1 * d.2.2.2.2.val * (c d.2.2.1)⁻¹)⁻¹, frameFlag (a d.1)) = _
  apply frameFlag_transport
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using d.2.2.2.2.prop

private theorem framedIncidencePoint_injective (a : X → Frame n) (b : Y → Frame n)
    (c : Z → Frame n) (ha : Function.Injective (frameFlag ∘ a))
    (hb : Function.Injective (frameFlag ∘ b)) (hc : Function.Injective (frameFlag ∘ c)) :
    Function.Injective (framedIncidencePoint a b c) := by
  rintro ⟨x, y, z, B, C⟩ ⟨x', y', z', B', C'⟩ h
  have hval := congrArg Subtype.val h
  have hx := ha (congrArg Prod.fst hval)
  have hy := hb ((framedIncidencePoint_second a b c _).symm.trans
    ((congrArg (inverseTranslateSecond n) hval).trans (framedIncidencePoint_second a b c _)))
  have hz := hc ((framedIncidencePoint_third a b c _).symm.trans
    ((congrArg (inverseTranslateThird n) hval).trans (framedIncidencePoint_third a b c _)))
  change x = x' at hx
  change y = y' at hy
  change z = z' at hz
  subst x' y' z'
  have hB : B = B' := by
    apply Subtype.ext
    have heq := congrArg (fun q => (a x)⁻¹ * q.2.1 * b y) hval
    simpa only [framedIncidencePoint, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      using heq
  have hC : C = C' := by
    apply Subtype.ext
    have heq := congrArg (fun q => (a x)⁻¹ * q.2.2 * c z) hval
    simpa only [framedIncidencePoint, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      using heq
  rw [hB, hC]

private theorem framedIncidencePoint_surjective (a : X → Frame n) (b : Y → Frame n)
    (c : Z → Frame n) : Function.Surjective (framedIncidencePoint a b c) := by
  rintro ⟨⟨P, g, h⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  have hb : ((((a x)⁻¹ * g * b y : Frame n) : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular := by
    apply (matrixFlag_units_inv_transport_eq_iff g (a x) (b y)).mp
    change flagTransport n (g⁻¹, frameFlag (a x)) = frameFlag (b y)
    rw [show frameFlag (a x) = P from hx]
    exact hy.symm
  have hc : ((((a x)⁻¹ * h * c z : Frame n) : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular := by
    apply (matrixFlag_units_inv_transport_eq_iff h (a x) (c z)).mp
    change flagTransport n (h⁻¹, frameFlag (a x)) = frameFlag (c z)
    rw [show frameFlag (a x) = P from hx]
    exact hz.symm
  refine ⟨⟨x, y, z, ⟨_, hb⟩, ⟨_, hc⟩⟩, Subtype.ext (Prod.ext hx (Prod.ext ?_ ?_))⟩
  all_goals simp only [framedIncidencePoint, mul_assoc, mul_inv_cancel_left, mul_inv_cancel,
    mul_one]

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Framed embeddings of the three flag charts give a homeomorphism onto their incidence. -/
def framedIncidenceHomeomorph (a : X → Frame n) (b : Y → Frame n) (c : Z → Frame n)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (ea : IsEmbedding (frameFlag ∘ a)) (eb : IsEmbedding (frameFlag ∘ b))
    (ec : IsEmbedding (frameFlag ∘ c)) :
    FramedIncidenceProduct n X Y Z ≃ₜ frameIncidence a b c := by
  let e := Equiv.ofBijective (framedIncidencePoint a b c)
    ⟨framedIncidencePoint_injective a b c ea.injective eb.injective ec.injective,
      framedIncidencePoint_surjective a b c⟩
  refine ⟨e, ?_, ?_⟩
  · apply Continuous.subtype_mk
    have hflag := ea.continuous.comp (continuous_fst :
      Continuous (Prod.fst : FramedIncidenceProduct n X Y Z → X))
    exact hflag.prodMk
      (((ha.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd.snd.snd.fst)
        |>.mul (hb.comp continuous_snd.fst).inv).prodMk
      ((ha.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd.snd.snd.snd)
        |>.mul (hc.comp continuous_snd.snd.fst).inv))
  · have heq (q : frameIncidence a b c) :
        (framedIncidencePoint a b c (e.symm q)).val = q.val :=
      congrArg Subtype.val (e.apply_symm_apply q)
    have h₁ : Continuous (fun q => (e.symm q).1) := by
      apply ea.continuous_iff.mpr
      exact (continuous_fst.comp continuous_subtype_val).congr fun q =>
        (congrArg Prod.fst (heq q)).symm
    have h₂ : Continuous (fun q => (e.symm q).2.1) := by
      apply eb.continuous_iff.mpr
      apply ((continuous_inverseTranslateSecond n).comp continuous_subtype_val).congr
      intro q
      exact (congrArg (inverseTranslateSecond n) (heq q)).symm.trans
        (framedIncidencePoint_second a b c (e.symm q))
    have h₃ : Continuous (fun q => (e.symm q).2.2.1) := by
      apply ec.continuous_iff.mpr
      apply ((continuous_inverseTranslateThird n).comp continuous_subtype_val).congr
      intro q
      exact (congrArg (inverseTranslateThird n) (heq q)).symm.trans
        (framedIncidencePoint_third a b c (e.symm q))
    have hB : Continuous (fun q => (e.symm q).2.2.2.1) := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      apply (((ha.comp h₁).inv.mul (continuous_snd.fst.comp continuous_subtype_val)).mul
        (hb.comp h₂)).congr
      intro q
      have he := congrArg (fun x => (a (e.symm q).1)⁻¹ * x.2.1 * b (e.symm q).2.1) (heq q)
      change (a (e.symm q).1)⁻¹ * q.val.2.1 * b (e.symm q).2.1 = (e.symm q).2.2.2.1.val
      simpa only [framedIncidencePoint, mul_assoc,
        inv_mul_cancel_left, inv_mul_cancel, mul_one] using he.symm
    have hC : Continuous (fun q => (e.symm q).2.2.2.2) := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      apply (((ha.comp h₁).inv.mul (continuous_snd.snd.comp continuous_subtype_val)).mul
        (hc.comp h₃)).congr
      intro q
      have he := congrArg (fun x => (a (e.symm q).1)⁻¹ * x.2.2 * c (e.symm q).2.2.1) (heq q)
      change (a (e.symm q).1)⁻¹ * q.val.2.2 * c (e.symm q).2.2.1 = (e.symm q).2.2.2.2.val
      simpa only [framedIncidencePoint, mul_assoc,
        inv_mul_cancel_left, inv_mul_cancel, mul_one] using he.symm
    exact h₁.prodMk (h₂.prodMk (h₃.prodMk (hB.prodMk hC)))

end SchubertIntersections
