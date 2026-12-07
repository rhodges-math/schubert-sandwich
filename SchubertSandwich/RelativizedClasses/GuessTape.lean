import Complexitylib.Models.TuringMachine.Subroutines.Counter

/-!
# Binary witness prefixes on tapes

A partial witness occupies the initial data cells, with the head immediately after its last bit.
Writing one chosen bit extends this exact tape representation by one cell.
-/

namespace RelativizedClasses

open Complexity

/-- The initialized binary tape with its head just beyond the represented word. -/
def witnessTape (bits : List Bool) : Tape :=
  { head := bits.length + 1, cells := (Tape.init (bits.map Γ.ofBool)).cells }

/-- An empty witness tape is the fresh blank tape after its start marker. -/
theorem witnessTape_nil : witnessTape [] = (Tape.init []).move .right := rfl


/-- The cell immediately beyond a represented witness is blank. -/
theorem witnessTape_read (bits : List Bool) : (witnessTape bits).read = Γ.blank := by
  exact Tape.init_ofBool_cells_ge bits bits.length le_rfl

/-- Appending a chosen bit is precisely one write followed by a rightward head move. -/
theorem witnessTape_append (bits : List Bool) (bit : Bool) :
    (witnessTape bits).writeAndMove (Γ.ofBool bit) .right = witnessTape (bits ++ [bit]) := by
  apply Tape.ext
  · simp [witnessTape, Tape.writeAndMove, Tape.move, Tape.write_head]
  · funext cell
    simp only [witnessTape, Tape.writeAndMove, Tape.move, Tape.write,
      Nat.add_one_ne_zero, ↓reduceIte]
    cases cell with
    | zero => simp [Function.update_of_ne]
    | succ index =>
        by_cases hlt : index < bits.length
        · rw [Function.update_of_ne (by omega)]
          rw [Tape.init_ofBool_cells_lt bits index hlt,
            Tape.init_ofBool_cells_lt (bits ++ [bit]) index (by simp; omega)]
          simp [hlt]
        · by_cases heq : index = bits.length
          · subst index
            rw [Function.update_self,
              Tape.init_ofBool_cells_lt (bits ++ [bit]) bits.length (by simp)]
            simp
          · rw [Function.update_of_ne (by omega),
              Tape.init_ofBool_cells_ge bits index (by omega),
              Tape.init_ofBool_cells_ge (bits ++ [bit]) index (by simp; omega)]

end RelativizedClasses
