import SchubertSandwich.Paper.ConditionalTargetLiftGates
import SchubertSandwich.Paper.ConditionalTargetIntervals

/-! # Quadratic constraints for one signed chart slab -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set
open scoped BigOperators Classical

/-- Chart, normal and interval-offset coordinates, all unscaled. -/
abbrev TargetSlabOriginal (ι : Type*) (d : ℕ) := ι ⊕ (Fin d ⊕ Fin d)

/-- The real value of the chosen sign of a maximal normal entry. -/
def targetNormalSign (negative : Bool) : ℝ := if negative then -1 else 1

/-- Both choices of normal sign have unit magnitude. -/
@[simp] theorem abs_targetNormalSign (negative : Bool) : |targetNormalSign negative| = 1 := by
  cases negative <;> simp [targetNormalSign]

/-- The original chart variables and normal and interval constraints for a fixed signed maximum. -/
def TargetSlabSignedDomain {ι : Type*} [DecidableEq ι] {d : ℕ} (box : TargetSlab d)
    (domain : Set (ι → ℝ)) (f : (ι → ℝ) → Fin d → ℝ) (τ : ℝ) (atIndex : Fin d)
    (negative : Bool) : Set (TargetSlabOriginal ι d → ℝ) :=
  {s |
    let x := fun i => s (.inl i)
    let normal := fun i => s (.inr (.inl i))
    let offset := fun i => s (.inr (.inr i))
    x ∈ domain ∧ chartNormal f x τ normal ∧ normal atIndex = targetNormalSign negative ∧
      (∀ i, box.lower i ≤ |normal i| ∧ |normal i| ≤ box.upper i) ∧
      (∀ i, |offset i| ≤ 1) ∧
      ∀ i ≠ box.pivot, f x i = box.center i + box.halfWidth i * offset i}

variable {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)

/-- The original coordinates followed by one variable per arithmetic gate. -/
abbrev TargetSlabWires := TargetSlabOriginal ι d ⊕ Fin p.size

/-- The two chart bounds, two row-action bounds and three remaining bounds per output. -/
abbrev TargetSlabWeakIndex (ι : Type*) (d : ℕ) :=
  (ι × Bool) ⊕ ((ι × Bool) ⊕ (Fin d × Fin 3))

/-- The gate equations, the signed entry, and the prescribed off-pivot output coordinates. -/
def targetSlabEquations (box : TargetSlab d) (out : Fin d → Fin p.size)
    (atIndex : Fin d) (negative : Bool) :
    Fin p.size ⊕ (Unit ⊕ Fin d) → MvPolynomial (TargetSlabWires (d := d) p) ℝ
  | .inl i => p.equation Sum.inl i
  | .inr (.inl _) => X (.inl (.inr (.inl atIndex))) - C (targetNormalSign negative)
  | .inr (.inr i) => if i = box.pivot then 0 else
      X (.inr (out i)) - (C (box.center i) + C (box.halfWidth i) * X (.inl (.inr (.inr i))))

/-- The cleared chart row action at one coordinate direction. -/
def targetSlabRow (Dout : Fin d → ι → Fin p.size) (j : ι) :
    MvPolynomial (TargetSlabWires (d := d) p) ℝ :=
  ∑ i : Fin d, X (.inl (.inr (.inl i))) * X (.inr (Dout i j))

/-- All weak inequalities for the box, absolute normal bounds and derivative row. -/
def targetSlabWeak (lower : ι → ℝ) (box : TargetSlab d)
    (Dout : Fin d → ι → Fin p.size) (τ : ℝ) :
    TargetSlabWeakIndex ι d → MvPolynomial (TargetSlabWires (d := d) p) ℝ
  | .inl (j, upper) => if upper then 1 - X (.inl (.inl j))
      else X (.inl (.inl j)) - C (lower j)
  | .inr (.inl (j, upper)) => if upper then C ((d : ℝ) * τ) - targetSlabRow p Dout j
      else C ((d : ℝ) * τ) + targetSlabRow p Dout j
  | .inr (.inr (i, k)) => Fin.cases
      (X (.inl (.inr (.inl i))) ^ 2 - C (box.lower i ^ 2))
      (fun k => Fin.cases
        (C (box.upper i ^ 2) - X (.inl (.inr (.inl i))) ^ 2)
        (fun _ => 1 - X (.inl (.inr (.inr i))) ^ 2) k) k

private theorem targetSlabRow_degree_le (Dout : Fin d → ι → Fin p.size) (j : ι) :
    (targetSlabRow p Dout j).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  exact fun _ _ => (totalDegree_mul _ _).trans (by simp)

end Sandwich
