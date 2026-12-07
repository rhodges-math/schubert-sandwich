import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastFamily

/-! # Reading contiguous output records from a common-input family -/

namespace RelativizedClasses

/-- A checked input-word equality transfers the evaluation through a routed stage. -/
theorem LayerSchedule.eval_routeInto {source target : LayerSchedule} (route : ℕ → AddressedGate)
    (input : Fin source.literalCount → Bool) (next : Fin target.literalCount → Bool)
    (h : (fun i : Fin target.literalCount => (route i.val).eval (source.contents input
      source.depth)) = next)
    (i : Fin target.resultCount) :
    (source.routeInto target route).circuit.eval input i = target.circuit.eval next i := by
  rw [eval_eq_contents, routeInto_contents, h, eval_eq_contents]

/-- The readout only packs a fixed-length prefix from each independently evaluated arm. -/
theorem broadcastFamily_recordReadout {family : ℕ → LayerSchedule} {blocks length : ℕ}
    (hL : ∀ j : Fin blocks, (family j.val).literalCount = (family 0).literalCount)
    (hW : ∀ j : Fin blocks, (family j.val).width = (family 0).width)
    (hD : ∀ j : Fin blocks, (family j.val).depth = (family 0).depth)
    (hR : ∀ j : ℕ, (family j).resultCount = length)
    (input : Fin (family 0).literalCount → Bool) (output : Fin blocks → Fin length → Bool)
    (eval : ∀ (r : Fin blocks) (i : Fin length),
      (family r.val).circuit.eval (input ∘ Fin.cast (hL r)) (i.cast (hR r.val).symm) = output r i) :
    (fun j : Fin (blocks * length) =>
      (broadcastFamily family blocks).contents input (broadcastFamily family blocks).depth
        (j.val / length * (family 0).width + j.val % length)) =
      (bitSource length).packBlocks output := by
  funext j
  obtain ⟨row, bit, e⟩ := exists_block_address j
  have hdiv : j.val / length = row.val := e ▸ block_address_div row bit
  have hmod : j.val % length = bit.val := e ▸ block_address_mod row bit
  simp only [LayerSchedule.packBlocks, hdiv, hmod, dite_eq_left bit.isLt]
  let k : Fin (family 0).width := (bit.cast (hR 0).symm).castLE (family 0).resultCount_le
  have g := broadcastFamily_contents hL hW hD input row k
  have e' : k.val = bit.val := rfl
  rw [e', ← hD row] at g
  have h := (family row.val).eval_eq_contents (input ∘ Fin.cast (hL row)) (bit.cast
    (hR row.val).symm)
  exact g.trans (h.symm.trans (eval row bit))

end RelativizedClasses
