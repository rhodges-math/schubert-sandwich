import SchubertSandwich.Paper.ConditionalDecoder.SlabRealFormula
import SchubertSandwich.Paper.ConditionalDecoder.SlabLabelOrders

/-! # The same slab signs in an explicit order -/

namespace Sandwich

open PolynomialSystems

variable {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)

local notation "E" => (Fin p.size ⊕ (Unit ⊕ Fin d))
local notation "I" => (TargetSlabWeakIndex ι d ⊕ Unit)
local notation "B" => (Fin d × Bool)
local notation "A" => TargetSlabAtomLabel p d

/-- Enumerate shared and alternative signs without a choice of finite-type numbering. -/
def orderedSlabSyntax {atoms eqs shared choices : ℕ}
    (a : A → Fin atoms) (e : E ≃ Fin eqs) (i : I ≃ Fin shared) (b : B ≃ Fin choices) :
    SignFormula atoms :=
  .conj (.conjoin (List.ofFn (a ∘ Sum.inr ∘ i.symm)))
    (.chooseSigns (List.ofFn fun sign : Fin choices =>
      List.ofFn fun j : Fin eqs => a (.inl (b.symm sign, e.symm j))))

private theorem conjugateIndexedSigns {α : Type*} {m atoms : ℕ}
    (e : α ≃ Fin m) (a : α → Fin atoms) (v : Fin atoms → Prop) :
    (SignFormula.conjoin (List.ofFn (a ∘ e.symm))).holds v ↔ ∀ i, v (a i) := by
  rw [SignFormula.conjoin_holds]
  constructor
  · intro h i
    apply h
    exact List.mem_ofFn.mpr ⟨e i, by simp⟩
  · intro h i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact h _

/-- Ordering the atoms changes no Boolean choices or shared constraints. -/
theorem orderedSlabSyntax_holds {atoms eqs shared choices : ℕ}
    (a : A → Fin atoms) (e : E ≃ Fin eqs) (i : I ≃ Fin shared) (b : B ≃ Fin choices)
    (v : Fin atoms → Prop) :
    (orderedSlabSyntax p a e i b).holds v ↔
      (∀ j : I, v (a (.inr j))) ∧ ∃ sign : B, ∀ j : E, v (a (.inl (sign, j))) := by
  unfold orderedSlabSyntax
  rw [SignFormula.holds]
  have hshared := conjugateIndexedSigns i (a ∘ Sum.inr) v
  rw [show (SignFormula.conjoin (List.ofFn (a ∘ Sum.inr ∘ i.symm))).holds v ↔
      ∀ j : I, v (a (.inr j)) from hshared]
  simp only [SignFormula.chooseSigns_holds]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨clause, hc, hall⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    refine ⟨b.symm j, ?_⟩
    have hc := (SignFormula.conjoin_holds _ v).mpr hall
    exact (conjugateIndexedSigns e (fun k => a (.inl (b.symm j, k))) v).mp hc
  · rintro ⟨sign, hall⟩
    let clause := List.ofFn fun j : Fin eqs => a (.inl (sign, e.symm j))
    refine ⟨clause, List.mem_ofFn.mpr ⟨b sign, by simp [clause]⟩, ?_⟩
    exact (SignFormula.conjoin_holds clause v).mp
      ((conjugateIndexedSigns e (fun k => a (.inl (sign, k))) v).mpr hall)

private theorem chooseSigns_size_of_uniform {atoms count : ℕ}
    (clauses : List (List (Fin atoms))) (uniform : ∀ c ∈ clauses, c.length = count) :
    (SignFormula.chooseSigns clauses).size = (2 * count + 2) * clauses.length + 1 := by
  induction clauses with
  | nil => simp [SignFormula.chooseSigns, SignFormula.size]
  | cons first rest ih =>
    simp only [SignFormula.chooseSigns, SignFormula.size, SignFormula.conjoin_size,
      uniform _ List.mem_cons_self, ih (fun _ h => uniform _ (List.mem_cons_of_mem _ h)),
      List.length_cons, Nat.mul_succ]
    omega

/-- The prefix syntax consists of the shared signs, then equal-size alternative clauses. -/
theorem orderedSlabSyntax_size {atoms eqs shared choices : ℕ}
    (a : A → Fin atoms) (e : E ≃ Fin eqs) (i : I ≃ Fin shared) (b : B ≃ Fin choices) :
    (orderedSlabSyntax p a e i b).size = 2 * shared + (2 * eqs + 2) * choices + 3 := by
  unfold orderedSlabSyntax
  rw [SignFormula.size, SignFormula.conjoin_size, chooseSigns_size_of_uniform (count := eqs) _ ?_]
  · simp only [List.length_ofFn]
    omega
  · intro c hc
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hc
    simp only [List.length_ofFn]

end Sandwich

