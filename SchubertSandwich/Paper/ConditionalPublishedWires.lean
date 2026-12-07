import SchubertSandwich.Paper.ConditionalLabelledWires

/-! # Publishing selected wires as output gates -/

noncomputable section

namespace Sandwich

/-- Add two gates per expression so every published output is a gate reference. -/
theorem exists_publishedWires {ι κ : Type*} [Fintype κ] (p : TargetRationalProgram ι)
    (f : κ → RationalWireExpr (ι ⊕ Fin p.size)) {D : Set (ι → ℝ)} {B G : ℕ}
    (hB : 1 ≤ B) (hp : p.Valid D B) (hg : ∀ i, (f i).gates ≤ G)
    (hf : ∀ i, (f i).Valid ((fun x => Sum.elim x (p.eval x)) '' D) B) :
    ∃ (q : TargetRationalProgram ι) (out : κ → Fin q.size),
      q.size ≤ p.size + Fintype.card κ * (G + 2) ∧ q.Valid D B ∧
      ∀ x i, q.eval x (out i) = (f i).eval (Sum.elim x (p.eval x)) := by
  let p' : LabelledWires ι (Fin 0) := ⟨p, Fin.elim0⟩
  let e (i : κ) := RationalWireExpr.add (f i) (.literal 0)
  let q := p'.next e
  have hgate (i : κ) : ∃ j, q.output i = Sum.inr j := by
    let b := Fintype.equivFin κ
    have hl (j : Fin (Fintype.card κ)) : ∃ k, ((e ∘ b.symm) j).compile.output = Sum.inr k :=
      ⟨_, rfl⟩
    obtain ⟨j, hj⟩ := WireBundle.compile_output_isGate (e ∘ b.symm) hl (b i)
    unfold q LabelledWires.next
    change ∃ k, p.expressionWire (e ∘ b.symm) (b i) = Sum.inr k
    rw [TargetRationalProgram.expressionWire, hj]
    exact ⟨_, rfl⟩
  choose out hout using hgate
  refine ⟨q.program, out, ?_, ?_, ?_⟩
  · apply LabelledWires.next_size_le
    intro i
    simpa [e, RationalWireExpr.gates, Nat.add_assoc] using Nat.add_le_add_right (hg i) 2
  · apply p'.next_valid _ hp
    intro i
    refine ⟨hf i, ?_⟩
    have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size = 1 := by decide
    change (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ B
    rwa [hz]
  · intro x i
    have he := p'.next_value e x i
    change Sum.elim x (q.program.eval x) (q.output i) = _ at he
    rw [hout] at he
    simpa [e, RationalWireExpr.eval] using he

end Sandwich
