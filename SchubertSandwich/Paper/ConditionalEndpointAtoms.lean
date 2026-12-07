import SchubertSandwich.Paper.ConditionalEndpointConstantWires
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.DerivativePolynomial
import SchubertSandwich.Paper.ConditionalDecoder.SlabSignAtoms

/-! # Quadratic polynomial conditions for the indexed endpoint -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

/-- The chart and arithmetic variables, one row variable per direction, the slab constants,
and finally the free output variable. -/
abbrev EndpointSlabWires {ι : Type*} (p : TargetRationalProgram ι) (d : ℕ) :=
  TargetSlabWires (d := d) p ⊕ (ι ⊕ (EndpointSlabConstant d ⊕ Unit))

variable {ι : Type*} {d L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => EndpointSlabWires p d
local notation "A" => TargetSlabAtomLabel p d

/-- Each arithmetic gate is encoded by its own equation. In all conditions on the slab,
the dyadic constants are read from the variables fixed by their linear equations. -/
def endpointSlabAtom (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool) :
    A → MvPolynomial W ℤ
  | .inl (_, .inl i) => rename Sum.inl (p.integralEquation literals Sum.inl i)
  | .inl ((i, negative), .inr (.inl _)) =>
      X (.inl (.inl (.inr (.inl i)))) - C (if negative then -1 else 1)
  | .inl (_, .inr (.inr i)) => if i = pivot then 0 else
      X (.inl (.inr (out i))) -
        (X (.inr (.inr (.inl (.midpoint i)))) +
          X (.inr (.inr (.inl (.halfLength i)))) * X (.inl (.inl (.inr (.inr i)))))
  | .inr (.inl (.inl (j, upper))) => if upper then 1 - X (.inl (.inl (.inl j))) else
      X (.inl (.inl (.inl j))) - C (lo j)
  | .inr (.inl (.inr (.inl (j, upper)))) =>
      let row := X (.inr (.inl j))
      if upper then C (if full then (d : ℤ) else 0) *
          X (.inr (.inr (.inl .tolerance))) ^ 2 - row ^ 2
      else row - rename Sum.inl (integralSlabRow p Dout j)
  | .inr (.inl (.inr (.inr (i, side)))) =>
      let n := X (.inl (.inl (.inr (.inl i))))
      Fin.cases (n ^ 2 - X (.inr (.inr (.inl (.lower i)))) ^ 2)
        (fun k => Fin.cases (X (.inr (.inr (.inl (.upper i)))) ^ 2 - n ^ 2)
          (fun _ => 1 - X (.inl (.inl (.inr (.inr i)))) ^ 2) k) side
  | .inr (.inr _) => X (.inl (.inr (out pivot))) + X (.inr (.inr (.inl .tolerance))) *
      X (.inl (.inl (.inr (.inr pivot)))) - X (.inr (.inr (.inr ())))

/-- The derivative link and all gates are equalities, and the bounded rows are inequalities. -/
def endpointSlabAtomSign (label : A) : SignTest :=
  match label with
  | .inr (.inl (.inr (.inl (_, false)))) => .eq
  | _ => targetSlabAtomSign p label

/-- A quadratic polynomial stays quadratic after subtracting another one. -/
private theorem degree2_sub {ν : Type*} {a b : MvPolynomial ν ℤ}
    (ha : a.totalDegree ≤ 2) (hb : b.totalDegree ≤ 2) : (a - b).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le ha hb)

private theorem degree2_add {ν : Type*} {a b : MvPolynomial ν ℤ}
    (ha : a.totalDegree ≤ 2) (hb : b.totalDegree ≤ 2) : (a + b).totalDegree ≤ 2 :=
  (totalDegree_add _ _).trans (max_le ha hb)

private theorem degree2_square {ν : Type*} (i : ν) :
    ((X i : MvPolynomial ν ℤ) ^ 2).totalDegree ≤ 2 := by rw [totalDegree_X_pow]

private theorem degree2_prod {ν : Type*} (i j : ν) :
    ((X i : MvPolynomial ν ℤ) * X j).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

/-- In this formula the variable products, including the derivative and offset tests,
all have degree at most two. -/
theorem endpointSlabAtom_degree (literals : Fin p.size → ℚ)
    (actual : ∀ i r, p.gate i = .constant r → r = literals i)
    (lo : ι → ℤ) (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size)
    (pivot : Fin d) (full : Bool) (label : A) :
    (endpointSlabAtom p literals lo out Dout pivot full label).totalDegree ≤ 2 := by
  classical
  rcases label with ⟨⟨i, negative⟩, gate | (_ | j)⟩ |
    ((⟨j, upper⟩ | (⟨j, upper⟩ | ⟨i, side⟩)) | ⟨⟩)
  · apply (totalDegree_rename_le _ _).trans
    let P := p.integralEquation literals (ρ := TargetSlabOriginal ι d) Sum.inl gate
    have hd : (map (Int.castRingHom ℝ) P).totalDegree = P.totalDegree := by
      rw [totalDegree, totalDegree, support_map_of_injective P (Int.cast_injective (α := ℝ))]
    change P.totalDegree ≤ 2
    rw [← hd, p.integralEquation_spec literals actual]
    apply (totalDegree_mul _ _).trans
    simpa only [totalDegree_C, zero_add] using p.equation_degree_le Sum.inl gate
  · exact degree2_sub (by rw [totalDegree_X]; decide) (by rw [totalDegree_C]; decide)
  · by_cases h : j = pivot
    · simp only [endpointSlabAtom, ite_eq_left h, totalDegree_zero, zero_le]
    · rw [endpointSlabAtom, ite_eq_right h]
      exact degree2_sub (by rw [totalDegree_X]; decide)
        (degree2_add (by rw [totalDegree_X]; decide) (degree2_prod _ _))
  · cases upper
    · exact degree2_sub (by rw [totalDegree_X]; decide) (by rw [totalDegree_C]; decide)
    · exact degree2_sub (by rw [totalDegree_one]; decide) (by rw [totalDegree_X]; decide)
  · cases upper
    · apply degree2_sub (by rw [totalDegree_X]; decide)
      apply (totalDegree_rename_le _ _).trans
      unfold integralSlabRow
      apply totalDegree_finsetSum_le
      exact fun _ _ => degree2_prod _ _
    · apply degree2_sub _ (degree2_square _)
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, totalDegree_X_pow, zero_add]
  · refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ => ?_) k) side
    · exact degree2_sub (degree2_square _) (degree2_square _)
    · exact degree2_sub (degree2_square _) (degree2_square _)
    · exact degree2_sub (by rw [totalDegree_one]; decide) (degree2_square _)
  · exact degree2_sub (degree2_add (by rw [totalDegree_X]; decide) (degree2_prod _ _))
      (by rw [totalDegree_X]; decide)

/-- Name each row of the enlarged system, including the constant-defining equations. -/
def endpointPolynomial (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (b start : ℕ) (table : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1)) :
    EndpointSlabConstant d ⊕ A → MvPolynomial W ℤ
  | .inl c => c.equation (fun a => .inr (.inr (.inl a))) b start table m
  | .inr atom => endpointSlabAtom p literals lo out Dout pivot full atom

/-- Adjoining the linear equations of the constants preserves the degree cap. -/
theorem endpointPolynomial_degree (literals : Fin p.size → ℚ)
    (hl : ∀ i r, p.gate i = .constant r → r = literals i)
    (lo : ι → ℤ) (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size)
    (pivot : Fin d) (full : Bool) (b start : ℕ) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (tag : EndpointSlabConstant d ⊕ A) :
    (endpointPolynomial p literals lo out Dout pivot full b start table m tag).totalDegree ≤ 2 := by
  cases tag with
  | inl c =>
      let wire (a : EndpointSlabConstant d) : W := .inr (.inr (.inl a))
      simp only [endpointPolynomial]
      exact (c.equation_degree wire b start table m).trans (by decide)
  | inr a => exact endpointSlabAtom_degree p literals hl lo out Dout pivot full a

end Sandwich
