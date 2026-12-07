import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Circuit

/-! # Read any valid indexed payload after stable compaction -/

namespace RelativizedClasses

/-- The order in the compacted circuit agrees with the stable list filter on
all its displayed output slots. -/
theorem stableCompactSchedule_getD {A : Type*} {source : LayerSchedule} {q width : ℕ}
    {flags payload : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (items : Fin (2 ^ q) → A) (p : A → Bool) (encode : A → Fin width → Bool) (default : A)
    (hp : ∀ j : Fin (2 ^ q), (flags j.val).eval (source.contents input source.depth) = p (items j))
    (hd : ∀ (j : Fin (2 ^ q)) (bit : Fin width), (payload (j.val * width + bit.val)).eval
      (source.contents input source.depth) = encode (items j) bit)
    (rank : Fin (2 ^ q)) (hrank : rank.val < ((List.ofFn items).filter p).length)
      (bit : Fin width) :
    (stableCompactSchedule source q width flags payload).circuit.eval input
      ⟨rank.val * width + bit.val, block_address_lt rank bit⟩ =
      encode (((List.ofFn items).filter p).getD rank.val default) bit := by
  let packed := (bitSource width).packBlocks (fun j => encode (items j))
  have eq (j : Fin (2 ^ q)) (b : Fin width) :
      packed ⟨j.val * width + b.val, block_address_lt j b⟩ = encode (items j) b := by
    simp only [packed, LayerSchedule.packBlocks, block_address_div j b, block_address_mod j b,
      dite_eq_left b.isLt]
  have hl (wire : Fin (2 ^ q * width)) :
      (payload wire.val).eval (source.contents input source.depth) = packed wire := by
    obtain ⟨j, b, h⟩ := exists_block_address wire
    have hwire : wire = ⟨j.val * width + b.val, block_address_lt j b⟩ := Fin.ext h
    rw [hwire, eq]
    exact hd j b
  rw [stableCompactSchedule_eval input _ packed hp hl rank bit]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hpass, hbit⟩
    have hs := prefixFlagCount_getD items p j hpass default
    rw [hj] at hs
    rwa [hs, ← eq]
  · intro h
    obtain ⟨j, hj, hpass, hlength⟩ := exists_source_of_filterIndex p (List.ofFn items)
      rank.val hrank
    let i : Fin (2 ^ q) := ⟨j, by simpa only [List.length_ofFn] using hj⟩
    have hitem : (List.ofFn items)[j] = items i := List.getElem_ofFn _
    have hp' : p (items i) = true := hitem ▸ hpass
    have hprefix : prefixFlagCount (fun k => p (items k)) i = rank.val :=
      (prefixFlagCount_of_predicate items p i).trans hlength
    have hs := prefixFlagCount_getD items p i hp' default
    rw [hprefix] at hs
    exact ⟨i, hprefix, hp', by rwa [eq, ← hs]⟩

end RelativizedClasses
