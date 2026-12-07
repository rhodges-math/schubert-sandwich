import SchubertSandwich.Paper.ConditionalDecoder.OrderedSlabSyntax
import SchubertSandwich.Paper.ConditionalDecoder.OrderedExponentNames

/-! # Explicit coefficient and atom numbering for a slab query -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

variable {ι : Type*} [Fintype ι] {d : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p
local notation "E" => (Fin p.size ⊕ (Unit ⊕ Fin d))
local notation "I" => (TargetSlabWeakIndex ι d ⊕ Unit)
local notation "B" => (Fin d × Bool)
local notation "A" => TargetSlabAtomLabel p d

/-- Fix the free output while substituting the explicit chart order for the internal labels. -/
def slabReindexWires {m : ℕ} (free : ι ≃ Fin m) : Equiv.Perm (Fin (Fintype.card W + 1)) :=
  extendQuantifiedPermutation ((Fintype.equivFin W).symm.trans (canonicalSlabWireOrder free p))

/-- The explicit atom and variable order can be read by arithmetic on the corresponding indices. -/
def targetSlabOrderedFormula {free atoms equations shared choices : ℕ} (wireOrder : ι ≃ Fin free)
    (a : A ≃ Fin atoms) (e : E ≃ Fin equations) (i : I ≃ Fin shared) (b : B ≃ Fin choices)
    (q : A → MvPolynomial (Fin (Fintype.card W + 1)) ℤ) : RealQEFormula :=
  RealQEFormula.oneExists (Fintype.card W) atoms
    (fun j => rename (slabReindexWires p wireOrder) (q (a.symm j)))
    (targetSlabAtomSign p ∘ a.symm) (orderedSlabSyntax p a e i b)

end Sandwich

