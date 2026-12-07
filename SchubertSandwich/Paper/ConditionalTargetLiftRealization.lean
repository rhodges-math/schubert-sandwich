import SchubertSandwich.Paper.ConditionalTargetLiftRead

/-! # Realization and compactness of the signed slab equations -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set
open scoped BigOperators Classical

variable {ι : Type*} [DecidableEq ι] {d : ℕ}
  (p : TargetRationalProgram ι)

local notation "R" => TargetSlabOriginal ι d
local notation "W" => TargetSlabWires (d := d) p

/-- The output and derivative wires give the chart formulas on the closed domain. -/
def TargetSlabProgramRep (lo : ι → ℝ) (f : (ι → ℝ) → Fin d → ℝ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) : Prop :=
  ∀ x ∈ Icc lo 1, (∀ i, p.eval x (out i) = f x i) ∧
    ∀ i j, p.eval x (Dout i j) = fderiv ℝ f x (Pi.single j 1) i

section

variable (lo : ι → ℝ) (f : (ι → ℝ) → Fin d → ℝ) (box : TargetSlab d)
  (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (τ : ℝ)
  (atIndex : Fin d) (negative : Bool)

local notation "Y" =>
  weakZeroSet (targetSlabEquations p box out atIndex negative) (targetSlabWeak p lo box Dout τ)
local notation "S" => TargetSlabSignedDomain box (Icc lo 1) f τ atIndex negative

/-- Reading original coordinates on a solution gives the signed slab and forces every gate. -/
theorem targetSlab_read_solution {L : ℕ} (hvalid : p.Valid (Icc lo 1) L)
    (hrep : TargetSlabProgramRep p lo f out Dout) (hbox : box.Valid)
    {z : W → ℝ} (hz : z ∈ Y) :
    z ∘ Sum.inl ∈ S ∧ ∀ i, z (.inr i) = p.eval (fun j => z (.inl (.inl j))) i := by
  let x : ι → ℝ := fun i => z (.inl (.inl i))
  obtain ⟨hx, hrow, hnorm, hoff⟩ := (targetSlabWeak_iff p lo box hbox Dout τ z).mp hz.2
  have hgate : ∀ i, z (.inr i) = p.eval x i := fun i =>
    p.eval_of_equations Sum.inl hvalid hx (fun j => hz.1 (.inl j)) i
  have hsign := (aeval_targetSlabSign p box out atIndex negative z).mp (hz.1 (.inr (.inl ())))
  obtain ⟨hV, hD⟩ := hrep x hx
  have hout i : z (.inr (out i)) = f x i := (hgate _).trans (hV i)
  have hderiv i j : z (.inr (Dout i j)) = fderiv ℝ f x (Pi.single j 1) i :=
    (hgate _).trans (hD i j)
  refine ⟨⟨hx, ⟨fun i => (hnorm i).2.trans (hbox.1 i).2.2.2, ⟨atIndex, ?_⟩,
    fun j => ?_⟩, hsign, hnorm, hoff, fun i hi => ?_⟩, hgate⟩
  · change |z (.inl (.inr (.inl atIndex)))| = 1
    rw [hsign, abs_targetNormalSign]
  · simpa only [aeval_targetSlabRow, hderiv, Function.comp_apply] using hrow j
  · exact (hout i).symm.trans
      ((aeval_targetSlabCoord p box out atIndex negative z hi).mp (hz.1 (.inr (.inr i))))

/-- A point of the signed slab extends by evaluation to a solution of the cleared constraints. -/
theorem targetSlab_valuation_mem {L : ℕ} (hvalid : p.Valid (Icc lo 1) L)
    (hrep : TargetSlabProgramRep p lo f out Dout) (hbox : box.Valid)
    {s : R → ℝ} (hs : s ∈ S) : p.valuation Sum.inl s ∈ Y := by
  let z := p.valuation Sum.inl s
  let x : ι → ℝ := s ∘ Sum.inl
  obtain ⟨hx, hnorm, hsign, hbounds, hoff, hcoords⟩ := hs
  have hx' : x ∈ Icc lo 1 := hx
  obtain ⟨hV, hD⟩ := hrep x hx'
  constructor
  · rintro (i | (_ | i))
    · exact p.equation_valuation Sum.inl s i hvalid hx'
    · exact (aeval_targetSlabSign p box out atIndex negative z).mpr hsign
    · by_cases hi : i = box.pivot
      · simp [targetSlabEquations, hi]
      · apply (aeval_targetSlabCoord p box out atIndex negative z hi).mpr
        exact (hV i).trans (hcoords i hi)
  · apply (targetSlabWeak_iff p lo box hbox Dout τ z).mpr
    refine ⟨hx', fun j => ?_, hbounds, hoff⟩
    dsimp only [x] at hD
    simp only [aeval_targetSlabRow, z, TargetRationalProgram.valuation,
      Sum.elim_inl, Sum.elim_inr, hD]
    exact hnorm.2.2 j

end

end Sandwich
