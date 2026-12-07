import SchubertSandwich.Paper.ConditionalDecoder.SlabLabelOrders

/-! # Number the derivative wires between the chart and the free output -/

namespace Sandwich

/-- Each free direction contributes one wire beyond the existing chart variables. -/
def squaredSlabVars (free gates d : ℕ) : ℕ :=
  free + (d + d) + gates + free

variable {ι : Type*} {f d : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)
local notation "W" => TargetSlabWires (d := d) p
local notation "V" => squaredSlabVars f p.size d

/-- The derivative wires follow the full chart block in the same order as the free directions. -/
def squaredSlabWireOrder : W ⊕ ι ≃ Fin V :=
  ((slabWireOrder free p).sumCongr free).trans finSumFinEquiv

/-- Every old chart coordinate has its original numerical position. -/
def squaredSlabWire (w : W) : Fin (V + 1) :=
  (squaredSlabWireOrder p free (.inl w)).castSucc

/-- The final free coordinate is last after both blocks of quantified variables. -/
abbrev squaredSlabOutput : Fin (V + 1) := Fin.last V

/-- An old atom can be transported by keeping the chart wires and relocating the free output. -/
noncomputable def squaredSlabOldWire [Fintype ι] : Fin (Fintype.card W + 1) → Fin (V + 1) :=
  Fin.lastCases (squaredSlabOutput (f := f) (d := d) p)
    (fun i => squaredSlabWire p free ((Fintype.equivFin W).symm i))

/-- The transported chart wire keeps its chart position. -/
@[simp]
private theorem squaredSlabOldWire_chart [Fintype ι] (w : W) :
    squaredSlabOldWire p free (targetSlabAtomWire p w) = squaredSlabWire p free w := by
  simp [squaredSlabOldWire, targetSlabAtomWire]

/-- Transport sends the old free output to the final position. -/
@[simp]
private theorem squaredSlabOldWire_output [Fintype ι] :
    squaredSlabOldWire (d := d) p free (Fin.last (Fintype.card W)) =
      squaredSlabOutput (f := f) (d := d) p := by
  simp [squaredSlabOldWire]

end Sandwich
