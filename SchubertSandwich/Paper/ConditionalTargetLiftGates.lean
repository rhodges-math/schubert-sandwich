import SchubertSandwich.Paper.ConditionalTargetCharts
import SchubertSandwich.RealAlgebraicSets.WeakInequalities

/-! # Quadratic equations for a finite rational program -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set

variable {ι ρ : Type*}

/-- The wires of a gate refer only to input coordinates and strictly earlier gates. -/
def TargetRationalProgram.wire (p : TargetRationalProgram ι) (input : ι → ρ)
    (i : Fin p.size) : ι ⊕ Fin i.val → ρ ⊕ Fin p.size :=
  Sum.elim (Sum.inl ∘ input) fun j => .inr ⟨j.val, j.isLt.trans i.isLt⟩

/-- One equation defines the output of a rational gate after clearing its denominator. -/
def TargetRationalProgram.equation (p : TargetRationalProgram ι) (input : ι → ρ)
    (i : Fin p.size) : MvPolynomial (ρ ⊕ Fin p.size) ℝ :=
  let val := X ∘ p.wire input i
  let out := X (Sum.inr i)
  match p.gate i with
  | .constant c => out - C c
  | .add a b => out - (val a + val b)
  | .sub a b => out - (val a - val b)
  | .mul a b => out - val a * val b
  | .div a b => out * val b - val a

/-- Each cleared equation has total degree at most two. -/
theorem TargetRationalProgram.equation_degree_le (p : TargetRationalProgram ι) (input : ι → ρ)
    (i : Fin p.size) : (p.equation input i).totalDegree ≤ 2 := by
  unfold TargetRationalProgram.equation
  dsimp only [Function.comp_apply]
  split
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  · exact (totalDegree_sub _ _).trans (max_le (by simp)
      ((totalDegree_add _ _).trans (max_le (by simp) (by simp))))
  · exact (totalDegree_sub _ _).trans (max_le (by simp)
      ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))))
  · exact (totalDegree_sub _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (by simp)))
  · exact (totalDegree_sub _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))

/-- The input and each evaluated gate determine the canonical full valuation. -/
def TargetRationalProgram.valuation (p : TargetRationalProgram ι) (input : ι → ρ)
    (x : ρ → ℝ) : ρ ⊕ Fin p.size → ℝ := Sum.elim x (p.eval (x ∘ input))

/-- On the positive-denominator domain the evaluated program satisfies all cleared equations. -/
theorem TargetRationalProgram.equation_valuation (p : TargetRationalProgram ι) (input : ι → ρ)
    (x : ρ → ℝ) (i : Fin p.size) {domain : Set (ι → ℝ)} {literalBits : ℕ}
    (valid : p.Valid domain literalBits) (hx : x ∘ input ∈ domain) :
    aeval (p.valuation input x) (p.equation input i) = 0 := by
  let v := p.valuation input x
  let q : ι ⊕ Fin i.val → ℝ := Sum.elim (x ∘ input) fun j =>
    p.eval (x ∘ input) ⟨j.val, j.isLt.trans i.isLt⟩
  have hread (j : ι ⊕ Fin i.val) : v (p.wire input i j) = q j := by
    cases j <;> rfl
  have hval : v (.inr i) = match p.gate i with
      | .constant c => c
      | .add a b => q a + q b
      | .sub a b => q a - q b
      | .mul a b => q a * q b
      | .div a b => q a / q b := by
    change p.eval (x ∘ input) i = _
    rw [TargetRationalProgram.eval]
    rfl
  change aeval v (p.equation input i) = 0
  cases hg : p.gate i with
  | constant c =>
    simp only [TargetRationalProgram.equation, hg, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_self_apply, sub_eq_zero]
    rw [hg] at hval
    exact hval
  | add a b =>
    simpa only [TargetRationalProgram.equation, hg, map_sub, map_add, Function.comp_apply,
      aeval_X, hread, sub_eq_zero] using hval
  | sub a b =>
    simpa only [TargetRationalProgram.equation, hg, map_sub, Function.comp_apply,
      aeval_X, hread, sub_eq_zero] using hval
  | mul a b =>
    simpa only [TargetRationalProgram.equation, hg, map_sub, map_mul, Function.comp_apply,
      aeval_X, hread, sub_eq_zero] using hval
  | div a b =>
    rw [hg] at hval
    simp only [TargetRationalProgram.equation, hg, map_sub, map_mul, Function.comp_apply,
      aeval_X, hread, sub_eq_zero]
    have hd : 0 < q b := by
      have hd := valid i
      rw [hg] at hd
      exact hd _ hx
    exact (eq_div_iff hd.ne').mp hval

/-- On the positive-denominator domain, cleared equations force exactly the evaluated gate. -/
theorem TargetRationalProgram.eval_of_equations (p : TargetRationalProgram ι) (input : ι → ρ)
    {domain : Set (ι → ℝ)} {literalBits : ℕ} (valid : p.Valid domain literalBits)
    {z : (ρ ⊕ Fin p.size) → ℝ} (hz : (fun i => z (.inl (input i))) ∈ domain)
    (he : z ∈ zeroSet (p.equation input)) (i : Fin p.size) :
    z (.inr i) = p.eval (fun i => z (.inl (input i))) i := by
  let x (i : ι) := z (.inl (input i))
  let q : ι ⊕ Fin i.val → ℝ := Sum.elim x fun j =>
    p.eval x ⟨j.val, j.isLt.trans i.isLt⟩
  have hread (j : ι ⊕ Fin i.val) : z (p.wire input i j) = q j := by
    cases j with
    | inl a => rfl
    | inr a => exact p.eval_of_equations input valid hz he ⟨a.val, a.isLt.trans i.isLt⟩
  have hi := he i
  change z (.inr i) = p.eval x i
  rw [TargetRationalProgram.eval]
  change z (.inr i) = match p.gate i with
    | .constant c => c
    | .add a b => q a + q b
    | .sub a b => q a - q b
    | .mul a b => q a * q b
    | .div a b => q a / q b
  cases hg : p.gate i with
  | constant c =>
    simpa only [TargetRationalProgram.equation, hg, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_self_apply, sub_eq_zero] using hi
  | add a b =>
    simpa only [TargetRationalProgram.equation, hg, map_sub, map_add, Function.comp_apply,
      aeval_X, hread, sub_eq_zero] using hi
  | sub a b =>
    simpa only [TargetRationalProgram.equation, hg, map_sub, Function.comp_apply,
      aeval_X, hread, sub_eq_zero] using hi
  | mul a b =>
    simpa only [TargetRationalProgram.equation, hg, map_sub, map_mul, Function.comp_apply,
      aeval_X, hread, sub_eq_zero] using hi
  | div a b =>
    have hd : 0 < q b := by
      have hd := valid i
      rw [hg] at hd
      exact hd x hz
    apply (eq_div_iff hd.ne').mpr
    simpa only [TargetRationalProgram.equation, hg, map_sub, map_mul, Function.comp_apply,
      aeval_X, hread, sub_eq_zero] using hi
termination_by i.val
decreasing_by exact Fin.isLt _

/-- Dropping the added wires is a bijection between the solutions of the cleared
gate equations and the original inputs with their evaluated output constraints. -/
def TargetRationalProgram.quadraticSolutionsEquiv (p : TargetRationalProgram ι) (input : ι → ρ)
    {domain : Set (ι → ℝ)} {literalBits : ℕ} (valid : p.Valid domain literalBits)
    (condition : (ρ ⊕ Fin p.size → ℝ) → Prop) :
    {x : ρ → ℝ // x ∘ input ∈ domain ∧ condition (p.valuation input x)} ≃
      {z : ρ ⊕ Fin p.size → ℝ // (fun i => z (.inl (input i))) ∈ domain ∧
        z ∈ zeroSet (p.equation input) ∧ condition z} := by
  have recover {z : ρ ⊕ Fin p.size → ℝ} (hz : (fun i => z (.inl (input i))) ∈ domain)
      (he : z ∈ zeroSet (p.equation input)) :
      p.valuation input (fun i => z (.inl i)) = z := by
    funext i
    cases i with
    | inl coordinate => rfl
    | inr gate => exact (p.eval_of_equations input valid hz he gate).symm
  refine
    { toFun := fun x => ⟨p.valuation input x, x.property.1,
        fun i => p.equation_valuation input x i valid x.property.1, x.property.2⟩
      invFun := fun z => ⟨fun i => z.val (.inl i), z.property.1, ?_⟩
      left_inv := fun x => Subtype.ext (by rfl)
      right_inv := fun z => Subtype.ext (recover z.property.1 z.property.2.1) }
  rw [recover z.property.1 z.property.2.1]
  exact z.property.2.2

/-- The quadratic encoding [BCSS98, Sections 2.6–2.7] preserves solutions bijectively. -/
theorem TargetRationalProgram.quadraticEncoding (p : TargetRationalProgram ι) (input : ι → ρ)
    {domain : Set (ι → ℝ)} {literalBits : ℕ} (valid : p.Valid domain literalBits)
    (condition : (ρ ⊕ Fin p.size → ℝ) → Prop) :
    (∀ i, (p.equation input i).totalDegree ≤ 2) ∧
      Nonempty ({x : ρ → ℝ // x ∘ input ∈ domain ∧ condition (p.valuation input x)} ≃
        {z : ρ ⊕ Fin p.size → ℝ // (fun i => z (.inl (input i))) ∈ domain ∧
          z ∈ zeroSet (p.equation input) ∧ condition z}) :=
  ⟨p.equation_degree_le input, ⟨p.quadraticSolutionsEquiv input valid condition⟩⟩

end Sandwich
