import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ExponentMatchDirectory

/-! # Match the two runtime degree words against a static projection arm -/

namespace RelativizedClasses

open Complexity

/-- The two degree numerals are contiguous in the guard's input. -/
def neffProjectionExpectedDegrees (q cap degree normalized : ℕ) : SturmExpectedExponent :=
  ⟨fun _ => decide (degree ≤ cap ∧ normalized ≤ cap),
    fun _ i => if i < 2 ^ q then degree.testBit i else normalized.testBit (i - 2 ^ q)⟩

/-- The guard reports one precisely for a legal, matching pair of degree words. -/
abbrev neffProjectionDegreeGuard (q cap degree normalized : ℕ) : LayerSchedule :=
  sturmExponentMatch (bitSource (2 * 2 ^ q)) 0 0 (q + 1) (2 ^ q) (fun _ i => i)
    (neffProjectionExpectedDegrees q cap degree normalized)

private theorem nat_eq_of_low_bits {width a b : ℕ} (ha : a < 2 ^ width) (hb : b < 2 ^ width)
    (hBits : ∀ i < width, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · exact hBits i hi
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le h), Nat.testBit_lt_two_pow (hb.trans_le h)]

/-- The bit comparison reads the complete runtime numerals, including high zeros. -/
theorem neffProjectionDegreeGuard_read {q cap degree normalized actualDegree actualNormalized : ℕ}
    (hCap : cap < 2 ^ (2 ^ q)) (hDegree : actualDegree < 2 ^ (2 ^ q))
    (hNormalized : actualNormalized < 2 ^ (2 ^ q)) (input : Fin (2 * 2 ^ q) → Bool)
    (hRaw : ∀ i : Fin (2 ^ q), (bitSource (2 * 2 ^ q)).contents input 0 i.val =
      actualDegree.testBit i.val)
    (hFactor : ∀ i : Fin (2 ^ q), (bitSource (2 * 2 ^ q)).contents input 0 (2 ^ q + i.val) =
      actualNormalized.testBit i.val) :
    let G := neffProjectionDegreeGuard q cap degree normalized
    G.contents input G.depth 0 = decide
      (degree ≤ cap ∧ normalized ≤ cap ∧ actualDegree = degree ∧ actualNormalized
        = normalized) := by
  intro G
  have hCapacity : 2 * 2 ^ q ≤ 2 ^ (q + 1) := by
    rw [pow_succ, Nat.mul_comm (2 ^ q) 2]
  let V := bitSource (2 * 2 ^ q)
  let read := V.contents input 0
  have h := sturmExponentMatch_read (q := 0) (t := 0) (c := q + 1) V hCapacity
    (fun _ i => i) (neffProjectionExpectedDegrees q cap degree normalized) input 0 0
  change G.contents input G.depth 0 = decide
    (decide (degree ≤ cap ∧ normalized ≤ cap) = true ∧
      ∀ b < 2 * 2 ^ q, read b = if b < 2 ^ q then degree.testBit b
        else normalized.testBit (b - 2 ^ q)) at h
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hd, hf⟩, hRead⟩
    refine ⟨hd, hf, nat_eq_of_low_bits hDegree (hd.trans_lt hCap) ?_,
      nat_eq_of_low_bits hNormalized (hf.trans_lt hCap) ?_⟩
    · intro i hi
      have hBit := hRead i (hi.trans_le (Nat.le_mul_of_pos_left _ (by decide)))
      rw [ite_eq_left hi] at hBit
      exact (hRaw ⟨i, hi⟩).symm.trans hBit
    · intro i hi
      have hIndex : 2 ^ q + i < 2 * 2 ^ q := by
        rw [Nat.two_mul]
        exact Nat.add_lt_add_left hi _
      have hBit := hRead (2 ^ q + i) hIndex
      rw [ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left] at hBit
      exact (hFactor ⟨i, hi⟩).symm.trans hBit
  · rintro ⟨hd, hf, hRawEq, hFactorEq⟩
    refine ⟨⟨hd, hf⟩, fun b hb => ?_⟩
    by_cases hi : b < 2 ^ q
    · rw [ite_eq_left hi, ← hRawEq]
      exact hRaw ⟨b, hi⟩
    · let i : Fin (2 ^ q) := ⟨b - 2 ^ q, by omega⟩
      rw [ite_eq_right hi, ← hFactorEq]
      have hi' : 2 ^ q + i.val = b := Nat.add_sub_of_le (Nat.le_of_not_gt hi)
      simpa only [hi'] using hFactor i

/-- The fixed numbers are read from their compact numerals without scanning the words. -/
theorem neffProjectionDegreeGuard_directory {q cap degree normalized : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat cap) (hd : DirectoryNat degree)
    (hn : DirectoryNat normalized) :
    LayerDirectory (fun x => neffProjectionDegreeGuard (q x) (cap x) (degree x) (normalized
      x)) := by
  let N := DirectoryNat.twoPow hq
  have expected : SturmExpectedExponentDirectory
      (fun x => neffProjectionExpectedDegrees (q x) (cap x) (degree x) (normalized x)) := by
    constructor
    · intro shape query hs hQuery
      exact (((hd.comp hs).le (hc.comp hs)).and ((hn.comp hs).le (hc.comp hs))).of_iff
        (fun _ => Iff.of_eq decide_eq_true_eq.symm)
    · intro shape query bit hs hQuery hb
      let N' := N.comp hs
      let first := hb.lt N'
      let raw := (hd.comp hs).testBit hb
      let normalized := (hn.comp hs).testBit (hb.sub N')
      refine ((first.and raw).or (first.not.and normalized)).of_iff (fun x => ?_)
      by_cases h : bit x < 2 ^ q (shape x) <;> simp [neffProjectionExpectedDegrees, h]
  exact sturmExponentMatchDirectory (LayerDirectory.source ((DirectoryNat.constant 2).mul N))
    (UnaryFn.const 0) (UnaryFn.const 0) (hq.add (UnaryFn.const 1)) N (fun _ _ hb => hb) expected

end RelativizedClasses
