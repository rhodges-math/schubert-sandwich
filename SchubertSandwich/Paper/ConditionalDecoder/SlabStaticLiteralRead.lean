import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabStaticReads
import SchubertSandwich.Paper.ConditionalDecoder.SlabQELiteralReads

/-! # Reading a static slab coefficient at its serialized literal address -/

noncomputable section

namespace Sandwich

open PolynomialSystems

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

local notation "monomialAt" => PolynomialSystems.denseMonomial
local notation "vars" => Fintype.card (TargetSlabWires (d := d) p)

end Sandwich
