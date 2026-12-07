import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Output.Port
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.CompactSignFrame

/-! # Final circuit output from the candidate sign and acceptance table -/

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Compact the candidates before writing the output. The original projection
words are read from the carried source bank. -/
abbrev qeAcceptedOutput (source : LayerSchedule) (q rowExponent polys degree factor inputWidth : ℕ)
    (polynomials flags payload : ℕ → AddressedGate) : LayerSchedule :=
  let atoms := polys * (degree + 1)
  let T := qeCompactSignWorker source.width rowExponent atoms flags payload
  let compact := qeCompactSignFrame source rowExponent atoms flags payload
  qeFreeOutputPort compact q polys degree (2 ^ rowExponent) factor inputWidth
    (fun i => ((polynomials i).restrict source.width).atOffset T.width) AddressedGate.copy

/-- The one bank of candidate profiles yields exactly the indexed accepted
formula's padded output word. -/
theorem qeAcceptedOutput_eval {source : LayerSchedule}
    {q rowExponent m D factor inputWidth : ℕ}
    {polynomials flags payload : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (p : Fin m → Polynomial ℤ) (items : Fin (2 ^ rowExponent) → QESignCandidate (m * (D + 1)))
    (hBase : ∀ (i : Fin m) (j : Fin (2 ^ q * 2 ^ q)),
      (polynomials (i.val * (2 ^ q * 2 ^ q) + j.val)).eval (source.contents input source.depth) =
        polynomialPrefixBits ((p i).map (Int.castRingHom (Word q))) j)
    (hFlags : ∀ i : Fin (2 ^ rowExponent),
      (flags i.val).eval (source.contents input source.depth) = (items i).1)
    (hPayload : ∀ (i : Fin (2 ^ rowExponent)) (j : Fin (1 + 2 * (m * (D + 1)))),
      (items i).1 = true →
      (payload (i.val * (1 + 2 * (m * (D + 1))) + j.val)).eval (source.contents input
        source.depth) =
        qeRetainedRowBits (items i).2 j)
    (hDegree : D + 1 ≤ 2 ^ q) (hp : ∀ i, (p i).natDegree ≤ D)
    (hFit : ∀ (a : Fin (m * (D + 1))) (i : ℕ),
      signedWordFits (2 ^ q) ((indexedDerivativeTest p D a).coeff i)) :
    List.ofFn ((qeAcceptedOutput source q rowExponent m D factor inputWidth
      polynomials flags payload).circuit.eval input) =
      (indexedSignDNF (indexedDerivativeTest p D) (qeAcceptedRows items)).outputWord factor
        inputWidth := by
  let T := qeCompactSignWorker source.width rowExponent (m * (D + 1)) flags payload
  let compact := qeCompactSignFrame source rowExponent (m * (D + 1)) flags payload
  let read := compact.contents input compact.depth
  obtain ⟨hCompacted, hSide⟩ := qeCompactSignFrame_contents input items hFlags hPayload
  obtain ⟨hPresence, hSigns⟩ := qePackedSignRows_flags hCompacted
  have hRead : (fun i => if _ : i < source.width then read (T.width + i) else false) =
      source.contents input source.depth := by
    funext i
    by_cases hi : i < source.width
    · rw [dite_eq_left hi]
      exact hSide ⟨i, hi⟩
    · rw [dite_eq_right hi, contents_zero_outside source input source.depth i hi]
  have hPoly (i : Fin m) (j : Fin (2 ^ q * 2 ^ q)) :
      (((polynomials (i.val * (2 ^ q * 2 ^ q) + j.val)).restrict source.width).atOffset
        T.width).eval read = polynomialPrefixBits ((p i).map (Int.castRingHom (Word q))) j := by
    rw [ParallelBitGate.eval_atOffset, AddressedGate.eval_restrict, hRead]
    exact hBase i j
  exact qeFreeOutputPort_eval (source := compact) (q := q) (D := D)
    (capacity := 2 ^ rowExponent) (factor := factor) (inputWidth := inputWidth)
    (base := fun i => ((polynomials i).restrict source.width).atOffset T.width)
    (retain := AddressedGate.copy) input p (qeAcceptedRows items) read hPoly (fun _ => rfl)
      (qeAcceptedRows_length_le items) hPresence hSigns hDegree hp hFit

/-- Compaction, retention and the final output encoder share a compact address directory. -/
theorem qeAcceptedOutput_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q rowExponent polys degree factor inputWidth : List Bool → ℕ}
    (hq : UnaryFn q) (hRows : UnaryFn rowExponent)
    (hm : DirectoryNat polys) (hd : DirectoryNat degree)
    (hf : DirectoryNat factor) (hi : DirectoryNat inputWidth)
    {polynomials flags payload : List Bool → ℕ → AddressedGate}
    (hPoly : DirectoryRouter fun x _ i => polynomials x i)
    (hFlags : DirectoryRouter fun x _ i => flags x i)
    (hPayload : DirectoryRouter fun x _ i => payload x i) :
    LayerDirectory (fun x => qeAcceptedOutput (source x) (q x) (rowExponent x)
      (polys x) (degree x) (factor x) (inputWidth x) (polynomials x) (flags x) (payload x)) := by
  let atoms := hm.mul (hd.add (DirectoryNat.constant 1))
  let rowStride := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul atoms)
  let T := stableCompactDirectory (LayerDirectory.source hs.width) hRows rowStride hFlags hPayload
  let stage := qeCompactSignFrame_directory hs hRows atoms hFlags hPayload
  apply qeFreeOutputPort_directory stage hq hm hd (DirectoryNat.twoPow hRows) hf hi
  · intro packet _ wire hp hl hw
    exact (hPoly hp hl hw).inBlock (hs.width.comp hp) (T.width.comp hp)
  · intro _ _ _ _ _ hw
    exact .copy hw

end RelativizedClasses
