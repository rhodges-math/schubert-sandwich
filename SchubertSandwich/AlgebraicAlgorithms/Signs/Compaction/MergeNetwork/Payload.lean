import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.TableCompression

/-! # Unselected candidate payloads do not affect the next table -/

namespace RelativizedClasses

private theorem stableSelectedPayload_eq {n : ℕ} (pass : Fin n → Bool)
    (first second : Fin n → Bool) (h : ∀ j, pass j = true → first j = second j) (r : ℕ) :
    ((((List.ofFn id).filter pass)[r]?).map first).getD false =
      ((((List.ofFn id).filter pass)[r]?).map second).getD false := by
  generalize he : ((List.ofFn id).filter pass)[r]? = chosen
  cases chosen with
  | none => rfl
  | some j =>
    have hj := (List.mem_filter.mp (List.mem_of_getElem? he)).2
    exact h j hj

/-- The compressed pattern bank only depends on the occupied candidate payloads. -/
theorem signTableCompression_patternAt_congr {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p p' : Fin (2 ^ q) → Fin wp → Bool) (s : Fin (2 ^ q) → Fin wq → Bool)
    (rank : Fin (2 ^ q)) (bit : Fin wp)
    (h : ∀ j, (signCramerFlags q m).circuit.eval src j = true → p j bit = p' j bit) :
    let dataQ := (bitSource wq).packBlocks s
    let input (p₀ : Fin (2 ^ q) → Fin wp → Bool) :=
      signTableCompressionInputs src ((bitSource wp).packBlocks p₀) dataQ
    let slot : Fin (2 ^ q * wp) := ⟨rank.val * wp + bit.val, block_address_lt rank bit⟩
    let i : Fin (signTableCompression q m wp wq).resultCount :=
      ⟨slot.val, slot.isLt.trans_le (Nat.le_add_right _ _)⟩
    (signTableCompression q m wp wq).circuit.eval (input p) i =
      (signTableCompression q m wp wq).circuit.eval (input p') i := by
  intro dataQ input slot i
  have hp := signTableCompression_patternAt (m := m) src p s rank bit
  have hp' := signTableCompression_patternAt (m := m) src p' s rank bit
  exact hp.trans ((stableSelectedPayload_eq _ _ _ h rank.val).trans hp'.symm)

/-- The compressed query bank only depends on the retained basis payloads. -/
theorem signTableCompression_queryAt_congr {q m wp wq : ℕ}
    (src : Fin (signCramerSource q).literalCount → Bool)
    (p : Fin (2 ^ q) → Fin wp → Bool) (s s' : Fin (2 ^ q) → Fin wq → Bool)
    (rank : Fin (2 ^ q)) (bit : Fin wq)
    (h : ∀ j, (signRowFlags q m).circuit.eval src j = true → s j bit = s' j bit) :
    let dataP := (bitSource wp).packBlocks p
    let input (s₀ : Fin (2 ^ q) → Fin wq → Bool) :=
      signTableCompressionInputs src dataP ((bitSource wq).packBlocks s₀)
    let slot : Fin (2 ^ q * wq) := ⟨rank.val * wq + bit.val, block_address_lt rank bit⟩
    let i : Fin (signTableCompression q m wp wq).resultCount :=
      ⟨2 ^ q * wp + slot.val, Nat.add_lt_add_left slot.isLt _⟩
    (signTableCompression q m wp wq).circuit.eval (input s) i =
      (signTableCompression q m wp wq).circuit.eval (input s') i := by
  intro dataP input slot i
  have hs := signTableCompression_queryAt (m := m) src p s rank bit
  have hs' := signTableCompression_queryAt (m := m) src p s' rank bit
  exact hs.trans ((stableSelectedPayload_eq _ _ _ h rank.val).trans hs'.symm)

end RelativizedClasses
