import SchubertSandwich.Paper.PieriPermutations

/-! # The initial values and relative cycle of the allocation construction -/

namespace Sandwich

open Permanents

/-- The four marked initial values in zero-based notation. -/
theorem pieriInitialValues_spec {m : ℕ} (a : AllocationIntervals m) :
    (∀ i : Fin (2 * m),
      (pieriInitial a (pieriOpening a i)).val = 3 * i.val ∧
      (pieriInitial a (pieriClosing a i)).val = 3 * i.val + 2 ∧
      (pieriInitial a (pieriIntermediate a i)).val = 3 * i.val + 1) ∧
    (pieriInitial a (pieriFinal a)).val = 3 * (2 * m) :=
  ⟨fun i => ⟨pieriInitial_opening a i, pieriInitial_closing a i, pieriInitial_intermediate a i⟩,
    pieriInitial_final a⟩

/-- The target multiplies the initial permutation by the cycle through the marked job triples. -/
theorem pieriTargetCycle_spec {m : ℕ} (a : AllocationIntervals m) :
    let tail := List.ofFn fun index : Fin ((2 * m) * 3) =>
      let pair := finProdFinEquiv.symm index
      if pair.2 = (0 : Fin 3) then pieriOpening a pair.1
      else if pair.2 = 1 then pieriClosing a pair.1 else pieriIntermediate a pair.1
    pieriTarget a = pieriInitial a * (pieriFinal a :: tail).formPerm := by
  have htail (i : Fin ((2 * m) * 3)) :
      pieriNumbering a (pieriCycleTailEvent m i) =
        (let pair := finProdFinEquiv.symm i
          if pair.2 = (0 : Fin 3) then pieriOpening a pair.1
          else if pair.2 = 1 then pieriClosing a pair.1 else pieriIntermediate a pair.1) := by
    unfold pieriCycleTailEvent
    dsimp only
    generalize (finProdFinEquiv : Fin (2 * m) × Fin 3 ≃ Fin ((2 * m) * 3)).symm i = pair
    obtain ⟨job, tag⟩ := pair
    fin_cases tag <;> rfl
  simp only [pieriTarget, pieriPositionCycle, pieriCycleList, List.map_cons, List.map_ofFn,
    pieriFinal]
  have he := funext htail
  change (⇑(pieriNumbering a) ∘ pieriCycleTailEvent m) = _ at he
  rw [he]

end Sandwich
