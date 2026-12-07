import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.Selection
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignCramerWords
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Core

/-! # Assemble the candidate matrix and selected Tarski words -/

namespace RelativizedClasses

/-- Carry the resident candidate matrix while the query keys gather the right-hand side. -/
def sturmMomentCramerFrame (S : LayerSchedule) (q t : ℕ)
    (E : SturmMomentRegisters) (matrixBase : ℕ) : LayerSchedule :=
  sturmCarryFrame S (sturmMomentSelect (bitSource S.width) q t E) (matrixBitWidth q)
    (fun i => .copy (matrixBase + i))

/-- Put the carried matrix first and its selected moment vector second. -/
def sturmMomentCramerRoute (q matrixStart wire : ℕ) : AddressedGate :=
  if wire < matrixBitWidth q then .copy (matrixStart + wire)
  else .copy (wire - matrixBitWidth q)

/-- Gather the chosen moment words and the packed matrix into the input of the sign Cramer
circuit. -/
def sturmMomentCramer (S : LayerSchedule) (q t : ℕ)
    (E : SturmMomentRegisters) (matrixBase : ℕ) : LayerSchedule :=
  let W := sturmMomentSelect (bitSource S.width) q t E
  (sturmMomentCramerFrame S q t E matrixBase).routeInto (signCramerSource q)
    (sturmMomentCramerRoute q W.width)

/-- The Cramer prefix contains the given matrix and each active row's selected moment, with zero for
inactive rows. -/
theorem sturmMomentCramer_prefix {S : LayerSchedule} {q t : ℕ} (E : SturmMomentRegisters)
    (matrixBase : ℕ) (input : Fin S.literalCount → Bool) (A : MatrixWord q)
    (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin (2 ^ t))
    (h : SturmMomentKeyReads E (S.contents input S.depth) active id)
    (words : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (hWords : ∀ j bit, S.contents input S.depth (E.wordBit j.val bit.val) = modularBit
      (words j) bit)
    (hMatrix : ∀ i : Fin (matrixBitWidth q), S.contents input S.depth (matrixBase + i.val)
      = matrixWordBits A i)
    (i : Fin (signCramerSource q).literalCount) :
    let T := sturmMomentCramer S q t E matrixBase
    T.contents input T.depth i.val =
      signCramerInputs A (fun row => if active row then words (id row) else 0) i := by
  intro T
  let V := bitSource S.width
  let W := sturmMomentSelect V q t E
  let K := sturmMomentCramerFrame S q t E matrixBase
  let keep : ℕ → AddressedGate := fun j => .copy (matrixBase + j)
  let read := S.contents input S.depth
  let args : Fin V.literalCount → Bool := fun j => read j.val
  have hk : V.contents args V.depth = read := sturmCopySource_contents S input
  have hRoute := LayerSchedule.routeInto_contents K (signCramerSource q)
    (sturmMomentCramerRoute q W.width) input
  refine (congrFun hRoute i.val).trans ((bitSource_contents _ i).trans ?_)
  by_cases hi : i.val < matrixBitWidth q
  · rw [sturmMomentCramerRoute, ite_eq_left hi, AddressedGate.eval, signCramerInputs,
    dite_eq_left hi]
    exact (sturmCarryFrame_retained S W _ keep input ⟨i.val, hi⟩).trans (hMatrix ⟨i.val, hi⟩)
  · rw [sturmMomentCramerRoute, ite_eq_right hi, AddressedGate.eval, signCramerInputs,
    dite_eq_right hi]
    have hi' : i.val < matrixBitWidth q + 2 ^ q * 2 ^ q := i.isLt
    let j : Fin (2 ^ q * 2 ^ q) := ⟨i.val - matrixBitWidth q, by omega⟩
    obtain ⟨row, bit, hj⟩ := exists_block_address j
    have hj' : j = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext hj
    change K.contents input K.depth j.val =
      signMomentBits (fun row => if active row then words (id row) else 0) j
    rw [hj', signMomentBits_at]
    refine (sturmCarryFrame_read S W _ keep input ⟨_, block_address_lt row bit⟩).trans ?_
    have hKeys : SturmMomentKeyReads E (V.contents args V.depth) active id := hk.symm ▸ h
    have hReads (u : Fin (2 ^ t)) (v : Fin (2 ^ q)) :
        V.contents args V.depth (E.wordBit u.val v.val) = modularBit (words u) v :=
      (congrFun hk _).trans (hWords u v)
    refine (sturmMomentSelect_eval E args active id hKeys
      (fun u v => modularBit (words u) v) hReads row bit).trans ?_
    cases active row
    · simp [modularBit]
    · simp

end RelativizedClasses
