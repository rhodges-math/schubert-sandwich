import SchubertSandwich.Paper.ConditionalTableBit
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordFirstFinish
import SchubertSandwich.StrongHardness.CertifiedWords

/-! # Few words have targets near the exceptional values

Appendix A bounds the number of words whose encoded targets lie near the exceptional values of
some balanced triple. By Lemma 6.34 every such word has a short description from which the
deterministic program `TableBit` returns all of its bits, so distinct words have distinct
descriptions.
-/

namespace Sandwich

open Complexity Encodings RelativizedClasses Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- A complete local evaluation has one value. -/
theorem RecordEvaluates.unique {Frame : Type} {controller : RecordController Frame}
    {frame : Frame} {bit bit' : Bool} (h : RecordEvaluates controller frame bit)
    (h' : RecordEvaluates controller frame bit') : bit = bit' := by
  obtain ⟨last, hlast, hmin⟩ := h.firstFinish
  obtain ⟨last', hlast', hmin'⟩ := h'.firstFinish
  rcases lt_trichotomy last last' with hl | hl | hl
  · exact absurd hlast (hmin' last hl bit)
  · subst hl
    exact RecordStack.finished.inj (hlast.symm.trans hlast')
  · exact absurd hlast' (hmin last' hl bit')

/-- The words of length `2 ^ ell` whose encoded targets lie within the encoding tolerance of the
exceptional values of some balanced triple of rank `n`. -/
noncomputable def nearExceptionalWords (b : Polynomial ℕ) (n ell : ℕ) :
    Finset (Fin (2 ^ ell) → Bool) := by
  classical
  exact Finset.univ.filter fun a => ∃ (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v),
    NearPolarExceptional u v w bal (encodedTargetRadius (b.eval n) d[n] (2 ^ ell))
      (targetFromBits (b.eval n) a)

private theorem wordValue_append_true (w : List Bool) :
    StrongHardness.wordValue (w ++ [true]) = StrongHardness.wordValue w + 2 ^ w.length := by
  induction w with
  | nil => simp [StrongHardness.wordValue]
  | cons b w ih =>
    simp only [List.cons_append, StrongHardness.wordValue, ih, List.length_cons, pow_succ]
    ring

private theorem length_lt_of_wordValue_append_true {w w' : List Bool}
    (h : StrongHardness.wordValue (w ++ [true]) = StrongHardness.wordValue (w' ++ [true])) :
    w.length < w'.length + 1 := by
  by_contra hlt
  have hle : w'.length + 1 ≤ w.length := by omega
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have h2 := StrongHardness.wordValue_lt w'
  rw [wordValue_append_true, wordValue_append_true] at h
  rw [pow_succ] at h1
  omega

private theorem wordValue_append_true_injective {w w' : List Bool}
    (h : StrongHardness.wordValue (w ++ [true]) = StrongHardness.wordValue (w' ++ [true])) :
    w = w' := by
  have hlen : w.length = w'.length := by
    have := length_lt_of_wordValue_append_true h
    have := length_lt_of_wordValue_append_true h.symm
    omega
  rw [wordValue_append_true, wordValue_append_true, hlen] at h
  exact StrongHardness.wordValue_injective hlen (by omega)

private theorem wordValue_append_true_lt (w : List Bool) :
    StrongHardness.wordValue (w ++ [true]) < 2 ^ (w.length + 1) := by
  simpa using StrongHardness.wordValue_lt (w ++ [true])

/-- Lemma 6.34 bounds the number of words near the exceptional values: at rank `n ≥ 2` and length
`2 ^ ell` with `0 < ell`, there are at most `2 ^ ((n + ell) ^ power + 1)` of them. The polynomial
`b` is the one of the encoding in Lemma 6.34. -/
theorem exists_nearExceptionalWords_card :
    ∃ (b : Polynomial ℕ) (power : ℕ), (∀ n ≥ 2, Nat.clog 2 (100 * n) + 4 ≤ b.eval n) ∧
      ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell →
        (nearExceptionalWords b n ell).card ≤ 2 ^ ((n + ell) ^ power + 1) := by
  classical
  obtain ⟨b, program, advicePower, _, -, -, -, -, hb, readout⟩ := conditionalTableBit
  refine ⟨b, advicePower, hb, fun {n ell} hn hell => ?_⟩
  have hdesc : ∀ a ∈ nearExceptionalWords b n ell, ∃ desc : List Bool,
      desc.length ≤ (n + ell) ^ advicePower ∧ ∀ r : Fin (2 ^ ell), ∃ frame,
        program.boot (encodeTableBit n desc r) = true :: frame ∧
        RecordEvaluates program.controller frame (a r) := by
    intro a ha
    simp only [nearExceptionalWords, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨desc, hlen, hbits⟩ := readout hn hell a ha
    exact ⟨desc, hlen, fun r => by
      obtain ⟨frame, hboot, heval, -⟩ := hbits r
      exact ⟨frame, hboot, heval⟩⟩
  choose! desc hlen hbits using hdesc
  let code : (Fin (2 ^ ell) → Bool) → ℕ := fun a => StrongHardness.wordValue (desc a ++ [true])
  calc (nearExceptionalWords b n ell).card
      ≤ (Finset.range (2 ^ ((n + ell) ^ advicePower + 1))).card := by
        refine Finset.card_le_card_of_injOn code (fun a ha => ?_) (fun a ha a' ha' h => ?_)
        · simp only [Finset.coe_range, Set.mem_Iio, code]
          exact (wordValue_append_true_lt _).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hlen a ha) 1))
        · have hd : desc a = desc a' := wordValue_append_true_injective h
          funext r
          obtain ⟨frame, hboot, heval⟩ := hbits a ha r
          obtain ⟨frame', hboot', heval'⟩ := hbits a' ha' r
          rw [hd, hboot'] at hboot
          have hf : frame' = frame := (List.cons.inj hboot).2
          subst hf
          exact RecordEvaluates.unique heval heval'
    _ = 2 ^ ((n + ell) ^ advicePower + 1) := Finset.card_range _

end Sandwich
