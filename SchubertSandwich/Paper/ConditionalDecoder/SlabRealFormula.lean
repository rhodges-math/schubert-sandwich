import SchubertSandwich.Paper.ConditionalDecoder.SlabSignAtoms

/-! # A one-block existential formula for the projected chart interval -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems RealAlgebraicSets Set

variable {ι : Type*} [Fintype ι] {d : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p
local notation "A" => TargetSlabAtomLabel p d
local notation "E" => (Fin p.size ⊕ (Unit ⊕ Fin d))
local notation "I" => (TargetSlabWeakIndex ι d ⊕ Unit)
local notation "B" => (Fin d × Bool)

private def slabClauses (e : A → Fin (Fintype.card A)) : List (List (Fin (Fintype.card A))) :=
  List.ofFn fun i : Fin (Fintype.card B) =>
    signIndices (ι := E) (fun j => e (.inl ((Fintype.equivFin B).symm i, j)))

private def slabBoolean (e : A → Fin (Fintype.card A)) : SignFormula (Fintype.card A) :=
  .conj (.conjoin (signIndices (ι := I) (e ∘ Sum.inr))) (.chooseSigns (slabClauses p e))

private theorem slabBoolean_size_le (e : A → Fin (Fintype.card A)) :
    (slabBoolean p e).size ≤ 2 * Fintype.card I +
      (2 * Fintype.card E + 2) * Fintype.card B + 3 := by
  unfold slabBoolean
  rw [SignFormula.size, SignFormula.conjoin_size]
  have hc (c : List (Fin (Fintype.card A))) (hc : c ∈ slabClauses p e) :
      c.length ≤ Fintype.card E := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    simp [signIndices]
  have h := SignFormula.chooseSigns_size_le (slabClauses p e) hc
  simp only [slabClauses, signIndices, List.length_ofFn] at h ⊢
  omega

private theorem slabBoolean_holds (e : A → Fin (Fintype.card A))
    (v : Fin (Fintype.card A) → Prop) : (slabBoolean p e).holds v ↔
      (∀ i : I, v (e (.inr i))) ∧ ∃ b : B, ∀ j : E, v (e (.inl (b, j))) := by
  simp only [slabBoolean, SignFormula.holds, signIndices_holds, Function.comp_apply,
    SignFormula.chooseSigns_holds]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    refine ⟨(Fintype.equivFin B).symm i, ?_⟩
    exact (signIndices_holds _ _).mp ((SignFormula.conjoin_holds _ _).mpr h)
  · rintro ⟨b, h⟩
    let c := signIndices (ι := E) (fun j => e (.inl (b, j)))
    refine ⟨c, List.mem_ofFn.mpr ⟨Fintype.equivFin B b, by simp [c]⟩, ?_⟩
    exact (SignFormula.conjoin_holds _ _).mp ((signIndices_holds _ _).mpr h)

variable [DecidableEq ι]

end Sandwich
