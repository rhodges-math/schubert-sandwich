import SchubertSandwich.Paper.ConditionalTargetCharts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Differentiation formulas for rational straight-line programs -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- A scalar directional derivative computed in gate order. -/
def TargetRationalProgram.tangent {ι : Type*} (p : TargetRationalProgram ι)
    (x v : ι → ℝ) (i : Fin p.size) : ℝ :=
  let read (j : Fin i.val) : ℝ := p.eval x ⟨j.val, j.isLt.trans i.isLt⟩
  let tangent (j : Fin i.val) : ℝ := p.tangent x v ⟨j.val, j.isLt.trans i.isLt⟩
  let y := Sum.elim x read
  let z := Sum.elim v tangent
  match p.gate i with
  | .constant _ => 0
  | .add a b => z a + z b
  | .sub a b => z a - z b
  | .mul a b => z a * y b + y a * z b
  | .div a b => (z a * y b - y a * z b) / (y b * y b)
termination_by i.val
decreasing_by exact Fin.isLt _

/-- The gate evaluations are differentiable at every point with positive denominators, and the
recursive tangent agrees with the Fréchet derivative in every direction. -/
theorem TargetRationalProgram.eval_fderiv {ι : Type*} [Fintype ι] (p : TargetRationalProgram ι)
    {D : Set (ι → ℝ)} {B : ℕ} (hp : p.Valid D B) {x : ι → ℝ} (hx : x ∈ D)
    (i : Fin p.size) :
    DifferentiableAt ℝ (fun y => p.eval y i) x ∧
      ∀ v, fderiv ℝ (fun y => p.eval y i) x v = p.tangent x v i := by
  let wire (a : ι ⊕ Fin i.val) (y : ι → ℝ) : ℝ :=
    Sum.elim y (fun j : Fin i.val => p.eval y ⟨j.val, j.isLt.trans i.isLt⟩) a
  let dWire (a : ι ⊕ Fin i.val) (v : ι → ℝ) : ℝ :=
    Sum.elim v (fun j : Fin i.val => p.tangent x v ⟨j.val, j.isLt.trans i.isLt⟩) a
  have hwire (a : ι ⊕ Fin i.val) : DifferentiableAt ℝ (wire a) x ∧
      ∀ v, fderiv ℝ (wire a) x v = dWire a v := by
    cases a with
    | inl j =>
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt (x := x)
      exact ⟨h.differentiableAt, fun v => DFunLike.congr_fun h.fderiv v⟩
    | inr j => exact p.eval_fderiv hp hx ⟨j.val, j.isLt.trans i.isLt⟩
  have he (y : ι → ℝ) :
      p.eval y i = match p.gate i with
        | .constant c => c
        | .add a b => wire a y + wire b y
        | .sub a b => wire a y - wire b y
        | .mul a b => wire a y * wire b y
        | .div a b => wire a y / wire b y := by
    rw [TargetRationalProgram.eval]
    rfl
  have ht (v : ι → ℝ) :
      p.tangent x v i = match p.gate i with
        | .constant _ => 0
        | .add a b => dWire a v + dWire b v
        | .sub a b => dWire a v - dWire b v
        | .mul a b => dWire a v * wire b x + wire a x * dWire b v
        | .div a b => (dWire a v * wire b x - wire a x * dWire b v) /
            (wire b x * wire b x) := by
    rw [TargetRationalProgram.tangent]
  cases hg : p.gate i with
  | constant c =>
    simp only [hg] at he ht
    have hh : (fun y => p.eval y i) = fun _ => c := funext he
    rw [hh]
    exact ⟨differentiableAt_const c, fun v => by rw [fderiv_const_apply, ht]; rfl⟩
  | add a b =>
    simp only [hg] at he ht
    have hh : (fun y => p.eval y i) = fun y => wire a y + wire b y := funext he
    rw [hh]
    refine ⟨(hwire a).1.add (hwire b).1, fun v => ?_⟩
    rw [fderiv_fun_add (hwire a).1 (hwire b).1, add_apply,
      (hwire a).2, (hwire b).2, ht]
  | sub a b =>
    simp only [hg] at he ht
    have hh : (fun y => p.eval y i) = fun y => wire a y - wire b y := funext he
    rw [hh]
    refine ⟨(hwire a).1.sub (hwire b).1, fun v => ?_⟩
    rw [fderiv_fun_sub (hwire a).1 (hwire b).1, sub_apply,
      (hwire a).2, (hwire b).2, ht]
  | mul a b =>
    simp only [hg] at he ht
    have hh : (fun y => p.eval y i) = fun y => wire a y * wire b y := funext he
    rw [hh]
    have hm := ((hwire a).1.hasFDerivAt.mul (hwire b).1.hasFDerivAt)
    refine ⟨hm.differentiableAt, fun v => ?_⟩
    rw [fderiv_fun_mul (hwire a).1 (hwire b).1, ht]
    simp only [add_apply, smul_apply,
      smul_eq_mul, (hwire a).2, (hwire b).2]
    ring
  | div a b =>
    simp only [hg] at he ht
    have hv := hp i
    rw [hg] at hv
    have hpos : 0 < wire b x := hv x hx
    have hh : (fun y => p.eval y i) = fun y => wire a y * (wire b y)⁻¹ := by
      simp only [← div_eq_mul_inv]
      exact funext he
    rw [hh]
    have hi := (hasFDerivAt_inv hpos.ne').comp x (hwire b).1.hasFDerivAt
    have hm := (hwire a).1.hasFDerivAt.mul hi
    refine ⟨hm.differentiableAt, fun v => ?_⟩
    change fderiv ℝ (fun y => wire a y * ((fun z : ℝ => z⁻¹) ∘ wire b) y) x v = _
    rw [fderiv_fun_mul (hwire a).1 hi.differentiableAt, hi.fderiv, ht]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply,
      (hwire a).2, (hwire b).2]
    field_simp [hpos.ne']
    ring
termination_by i.val
decreasing_by exact Fin.isLt _

end Sandwich
