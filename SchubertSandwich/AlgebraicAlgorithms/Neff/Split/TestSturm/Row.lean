import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestStageKit
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Candidate

/-! # Tests layer: one degree row of the strict Sturm table

For a pair `(p, r)` loaded as `remainderPairBits p r` and a degree `j ≤ deg r`, the row arm
`sturmRowArm q size (deg p) (deg r) j` returns the zero tests and sign bits of
`D_j = det (integerRemainderFrame p r j size)`, of `N_j(0)` and `N_j(1)` for
`N_j = integerRemainderNumerator p r j size`, and the sign bits of every Cramer word `C_{j,k}`.
-/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Numerator rows except the last (denominator) row. -/
def sturmRowSumGate (q b i : ℕ) : AddressedGate :=
  if b < 2 ^ q - 1 then .copy (b * (wordSumSchedule q).width + i) else .constant false

/-- Numerator coefficient rows, with their sum (the value at `1`) in front. -/
abbrev sturmNumeratorStage (q size A B j : ℕ) : LayerSchedule :=
  (remainderNumeratorSchedule q size A B j).extendWith (wordSumSchedule q)
    (wordSumRoute q (sturmRowSumGate q))

/-- The numerator stage beside the whole Cramer bank. -/
abbrev sturmRowWords (q size A B j : ℕ) : LayerSchedule :=
  (sturmNumeratorStage q size A B j).parallelPair (remainderDeterminantBank q size A B j)

/-- Address of bit `bit` of Cramer slot `slot` in `sturmRowWords`. -/
def sturmRowCramerAddr (q size A B j slot bit : ℕ) : ℕ :=
  (sturmNumeratorStage q size A B j).resultCount +
    (slot * (remainderDeterminantSchedule q size A B j 0).width + bit)

/-- Zero tests: block `0` the denominator `D_j`, block `1` the value at `0`, block `2` at `1`. -/
def sturmRowZeroGate (q size A B j blk i : ℕ) : AddressedGate :=
  if blk = 0 then .copy (sturmRowCramerAddr q size A B j (2 ^ q) i)
  else if blk = 1 then .copy ((wordSumSchedule q).width + i)
  else .copy i

/-- The row arm. -/
abbrev sturmRowArm (q size A B j : ℕ) : LayerSchedule :=
  (sturmRowWords q size A B j).extendWith ((balancedDisjunction q).replicate 3)
    (blockRoute (balancedDisjunction q).width (balancedDisjunction q).literalCount
      (sturmRowZeroGate q size A B j))

/-! ## Arithmetic facts -/

/-- Numerator coefficients vanish from degree `deg p + deg r` on. -/
theorem integerRemainderNumerator_coeff_eq_zero (p r : ℤ[X]) (j size k : ℕ)
    (hk : p.natDegree + r.natDegree ≤ k) :
    (integerRemainderNumerator p r j size).coeff k = 0 := by
  rw [integerRemainderNumerator_coeff]
  apply Finset.sum_eq_zero
  intro t _
  have ht : t.val < remainderCoefficientCount (p.map (Int.castRingHom ℚ)) (r.map
    (Int.castRingHom ℚ)) j :=
    t.isLt
  have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  simp only [remainderCoefficientCount, natDegree_map_eq_of_injective hf] at ht
  by_cases h1 : t.val < r.natDegree - j
  · rw [ite_eq_left h1]
    split_ifs with h2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · rw [mul_zero]
  · rw [ite_eq_right h1]
    split_ifs with h2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · rw [mul_zero]

/-- The Cramer word at the last matrix address is the unmodified integer remainder frame. -/
theorem cramerWord_last (p r : ℤ[X]) (j size n : ℕ)
    (hn : (r.natDegree - j) + (p.natDegree - j) ≤ n) :
    remainderCramerWordMatrix p r j ((r.natDegree - j) + (p.natDegree - j)) n size =
      integerRemainderFrame p r j size := by
  ext i k
  simp [remainderCramerWordMatrix, not_lt.mpr hn]

private theorem modularBit_zero_word {q : ℕ} (i : Fin (2 ^ q)) : modularBit (0 : Word q) i
    = false := by
  simp [modularBit]

/-! ## The numerator stage -/

section Run

variable {q size : ℕ} (hsize : size + 1 ≤ 2 ^ q) (hq : 0 < q) (p r : ℤ[X]) (j : ℕ)
  (ha : r.natDegree + p.natDegree ≤ size) (hj : j ≤ p.natDegree) (hk : j ≤ r.natDegree)
include hsize hq ha hj hk

omit hsize hq ha hj hk in
private theorem numerator_width_ge :
    2 ^ q ≤ (remainderNumeratorSchedule q size p.natDegree r.natDegree j).width := by
  have h1 : (remainderNumeratorSchedule q size p.natDegree r.natDegree j).resultCount =
      2 ^ q * (wordSumSchedule q).width := rfl
  have h2 : 2 ^ q ≤ (wordSumSchedule q).width := by
    have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
    exact this ▸ (wordSumSchedule q).resultCount_le
  have h3 := (remainderNumeratorSchedule q size p.natDegree r.natDegree j).resultCount_le
  have h4 : (wordSumSchedule q).width ≤ 2 ^ q * (wordSumSchedule q).width :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q)
  omega

/-- The numerator stage: value at `1` in front, value at `0` at offset `(wordSumSchedule
q).width`. -/
theorem sturmNumeratorStage_run (i : Fin (2 ^ q)) :
    let S := sturmNumeratorStage q size p.natDegree r.natDegree j
    let N := integerRemainderNumerator p r j size
    S.contents (remainderPairBits p r) S.depth i.val = modularBit ((N.eval 1 : ℤ) : Word q) i ∧
      S.contents (remainderPairBits p r) S.depth ((wordSumSchedule q).width + i.val) =
        modularBit ((N.eval 0 : ℤ) : Word q) i := by
  intro S N
  let T := remainderNumeratorSchedule q size p.natDegree r.natDegree j
  let read := T.contents (remainderPairBits p r) T.depth
  have hn2 : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have hrow (b : Fin (2 ^ q)) (hb : b.val ≠ 2 ^ q - 1) (bit : Fin (2 ^ q)) :
      read (b.val * (wordSumSchedule q).width + bit.val) = modularBit ((N.coeff b.val : ℤ)
        : Word q) bit :=
    remainderNumeratorSchedule_coeff hsize hq p r j ha hj hk b bit hb
  constructor
  · have hw : i.val < (wordSumSchedule q).width :=
      i.isLt.trans_le (by
        have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
        exact this ▸ (wordSumSchedule q).resultCount_le)
    change (T.extendWith (wordSumSchedule q) (wordSumRoute q (sturmRowSumGate q))).contents
      _ _ i.val = _
    rw [LayerSchedule.extendWith_core _ _ _ _ hw]
    let values : ℕ → Word q := fun b => if b < 2 ^ q - 1 then ((N.coeff b : ℤ) : Word q) else 0
    rw [wordSum_routed (sturmRowSumGate q) read values ?_ i]
    · congr 1
      have hdeg : N.natDegree < 2 ^ q - 1 := by
        by_contra hc
        have hc' : 2 ^ q - 1 ≤ N.natDegree := le_of_not_gt hc
        have hne : N ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hc'
          omega
        have := integerRemainderNumerator_coeff_eq_zero p r j size N.natDegree (by omega)
        exact (leadingCoeff_ne_zero.mpr hne) this
      rw [eval_eq_sum_range' hdeg]
      simp only [one_pow, mul_one, Int.cast_sum]
      have hsplit : ∑ b ∈ Finset.range (2 ^ q), values b =
          ∑ b ∈ Finset.range (2 ^ q - 1), values b + values (2 ^ q - 1) := by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [hsplit]
      simp only [values, lt_irrefl, ite_false, add_zero]
      apply Finset.sum_congr rfl
      intro b hb
      rw [ite_eq_left (Finset.mem_range.mp hb)]
    · intro b bit
      unfold sturmRowSumGate values
      by_cases hb : b.val < 2 ^ q - 1
      · rw [ite_eq_left hb, ite_eq_left hb, AddressedGate.eval]
        exact hrow b (by omega) bit
      · rw [ite_eq_right hb, ite_eq_right hb, AddressedGate.eval, modularBit_zero_word]
  · have hk0 : i.val < T.width := i.isLt.trans_le (numerator_width_ge (q := q) (size := size) p r j)
    change (T.extendWith (wordSumSchedule q) (wordSumRoute q (sturmRowSumGate q))).contents _ _
      ((wordSumSchedule q).width + i.val) = _
    rw [LayerSchedule.extendWith_kept _ _ _ _ hk0, ← coeff_zero_eq_eval_zero]
    have h0 := hrow ⟨0, Nat.two_pow_pos q⟩ (by simp only; omega) i
    simpa only [zero_mul, zero_add] using h0

/-- The row words: values at `0, 1` and the Cramer bank. -/
theorem sturmRowWords_run :
    let W := sturmRowWords q size p.natDegree r.natDegree j
    let N := integerRemainderNumerator p r j size
    let active := (r.natDegree - j) + (p.natDegree - j)
    let out := W.contents (remainderPairBits p r) W.depth
    (∀ i : Fin (2 ^ q), out i.val = modularBit ((N.eval 1 : ℤ) : Word q) i) ∧
      (∀ i : Fin (2 ^ q), out ((wordSumSchedule q).width + i.val) = modularBit ((N.eval 0 : ℤ)
        : Word q) i) ∧
      (∀ (slot : Fin (2 ^ q + 1)) (bit : Fin (2 ^ q)),
        out (sturmRowCramerAddr q size p.natDegree r.natDegree j slot.val bit.val) =
          modularBit ((remainderCramerWordMatrix p r j active slot.val size).det : Word q)
            bit) := by
  intro W N active out
  let L := sturmNumeratorStage q size p.natDegree r.natDegree j
  let R := remainderDeterminantBank q size p.natDegree r.natDegree j
  have hlit : R.literalCount = L.literalCount := rfl
  have hwsr : (wordSumSchedule q).resultCount = 2 ^ q := rfl
  have hws := (wordSumSchedule q).resultCount_le
  have hLres : L.resultCount = (wordSumSchedule q).width +
      (remainderNumeratorSchedule q size p.natDegree r.natDegree j).width := rfl
  have hleft (k : ℕ) (hk' : k < L.resultCount) :
      out k = L.contents (remainderPairBits p r) L.depth k := by
    have h := LayerSchedule.parallelPair_left hlit (remainderPairBits p r) ⟨k, hk'⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
    exact h
  have hrun := sturmNumeratorStage_run hsize hq p r j ha hj hk
  have hge := numerator_width_ge (q := q) (size := size) p r j
  refine ⟨fun i => ?_, fun i => ?_, fun slot bit => ?_⟩
  · rw [hleft i.val (by omega)]
    exact (hrun i).1
  · rw [hleft _ (by omega)]
    exact (hrun i).2
  · have hbank := (remainderDeterminantBank_contents hsize p r j ha hj hk).1 slot bit
    let S := remainderDeterminantSchedule q size p.natDegree r.natDegree j 0
    let A := remainderDeterminantArms q size p.natDegree r.natDegree j
    have hresult : 2 ^ q ≤ S.resultCount := by
      change 2 ^ q ≤ (if Even size then bitSource (2 ^ q) else wordSubtractSchedule q).resultCount
      split <;> rfl
    have hw : slot.val * S.width + bit.val < A.width :=
      (block_address_lt slot (bit.castLE (hresult.trans S.resultCount_le))).trans_le
        (le_max_right _ _)
    have hR : slot.val * S.width + bit.val < R.resultCount := by
      change _ < A.width + 2 * (2 ^ q * 2 ^ q)
      omega
    have h := LayerSchedule.parallelPair_right hlit (remainderPairBits p r) ⟨_, hR⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
    exact h.trans hbank

omit hsize hq ha hj hk in
/-- Positions of the row words are inside the register array. -/
theorem sturmRowWords_bounds :
    let W := sturmRowWords q size p.natDegree r.natDegree j
    (∀ i < 2 ^ q, i < W.width ∧ (wordSumSchedule q).width + i < W.width) ∧
      ∀ slot ≤ 2 ^ q, ∀ bit < 2 ^ q,
        sturmRowCramerAddr q size p.natDegree r.natDegree j slot bit < W.width := by
  intro W
  let L := sturmNumeratorStage q size p.natDegree r.natDegree j
  let R := remainderDeterminantBank q size p.natDegree r.natDegree j
  have hres : W.resultCount = L.resultCount + R.resultCount := rfl
  have hW := W.resultCount_le
  have hge := numerator_width_ge (q := q) (size := size) p r j
  have hLres : L.resultCount = (wordSumSchedule q).width +
      (remainderNumeratorSchedule q size p.natDegree r.natDegree j).width := rfl
  refine ⟨fun i hi => ⟨by omega, by omega⟩, fun slot hslot bit hbit => ?_⟩
  let S := remainderDeterminantSchedule q size p.natDegree r.natDegree j 0
  let A := remainderDeterminantArms q size p.natDegree r.natDegree j
  have hresult : 2 ^ q ≤ S.resultCount := by
    change 2 ^ q ≤ (if Even size then bitSource (2 ^ q) else wordSubtractSchedule q).resultCount
    split <;> rfl
  have hw : slot * S.width + bit < A.width :=
    (block_address_lt (⟨slot, by omega⟩ : Fin (2 ^ q + 1))
      (⟨bit, by have := S.resultCount_le; omega⟩ : Fin S.width)).trans_le (le_max_right _ _)
  have hR : R.resultCount = A.width + 2 * (2 ^ q * 2 ^ q) := rfl
  change L.resultCount + (slot * S.width + bit) < W.width
  omega

/-- The row arm: zero tests and sign bits. -/
theorem sturmRowArm_run
    (hD : signedWordFits (2 ^ q) (integerRemainderFrame p r j size).det)
    (hN0 : signedWordFits (2 ^ q) ((integerRemainderNumerator p r j size).eval 0))
    (hN1 : signedWordFits (2 ^ q) ((integerRemainderNumerator p r j size).eval 1))
    (hC : ∀ k < 2 ^ q, signedWordFits (2 ^ q)
      (remainderCramerWordMatrix p r j ((r.natDegree - j) + (p.natDegree - j)) k size).det) :
    let R := sturmRowArm q size p.natDegree r.natDegree j
    let out := R.contents (remainderPairBits p r) R.depth
    let D := (integerRemainderFrame p r j size).det
    let N := integerRemainderNumerator p r j size
    out 0 = decide (D ≠ 0) ∧ out (2 ^ q) = decide (N.eval 0 ≠ 0) ∧
      out (2 * 2 ^ q) = decide (N.eval 1 ≠ 0) ∧
      out (3 * 2 ^ q + sturmRowCramerAddr q size p.natDegree r.natDegree j (2 ^ q) (2 ^ q - 1)) =
        decide (D < 0) ∧
      out (3 * 2 ^ q + ((wordSumSchedule q).width + (2 ^ q - 1))) = decide (N.eval 0 < 0) ∧
      out (3 * 2 ^ q + (2 ^ q - 1)) = decide (N.eval 1 < 0) ∧
      ∀ k < 2 ^ q, out (3 * 2 ^ q + sturmRowCramerAddr q size p.natDegree r.natDegree j k
        (2 ^ q - 1)) =
        decide ((remainderCramerWordMatrix p r j ((r.natDegree - j) + (p.natDegree - j)) k
          size).det < 0) := by
  intro R out D N
  let W := sturmRowWords q size p.natDegree r.natDegree j
  let wout := W.contents (remainderPairBits p r) W.depth
  let Z := balancedDisjunction q
  obtain ⟨h1, h0, hc⟩ := sturmRowWords_run hsize hq p r j ha hj hk
  obtain ⟨hb1, hb2⟩ := sturmRowWords_bounds (q := q) (size := size) p r j
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hactive : (r.natDegree - j) + (p.natDegree - j) ≤ 2 ^ q := by omega
  have hlast := cramerWord_last p r j size (2 ^ q) hactive
  have hcD (bit : Fin (2 ^ q)) : wout (sturmRowCramerAddr q size p.natDegree r.natDegree j
    (2 ^ q) bit.val) =
      modularBit (D : Word q) bit := by
    have := hc ⟨2 ^ q, by omega⟩ bit
    rw [hlast] at this
    exact this
  have hkept (k : ℕ) (hk' : k < W.width) : out (3 * 2 ^ q + k) = wout k :=
    LayerSchedule.extendWith_kept _ _ _ _ hk'
  have hzero (blk : Fin 3) (x : ℤ) (hx : signedWordFits (2 ^ q) x)
      (hgate : ∀ i : Fin (2 ^ q), (sturmRowZeroGate q size p.natDegree r.natDegree j blk.val
        i.val).eval wout =
        modularBit (x : Word q) i) :
      out (blk.val * 2 ^ q) = decide (x ≠ 0) := by
    let z0 : Fin Z.width := ⟨0, hn⟩
    have hk' : blk.val * 2 ^ q + z0.val < (Z.replicate 3).width :=
      block_address_lt blk z0
    have e : blk.val * 2 ^ q = blk.val * Z.width + z0.val := by simp [Z, z0]
    change (W.extendWith (Z.replicate 3) _).contents _ _ (blk.val * 2 ^ q) = _
    rw [e, LayerSchedule.extendWith_core _ _ _ _ hk', replicate_blockRoute Z _ wout blk z0]
    have hev := Z.eval_eq_contents (fun i => (sturmRowZeroGate q size p.natDegree r.natDegree
      j blk.val
      i.val).eval wout) 0
    change _ = Z.contents _ Z.depth z0.val at hev
    rw [← hev, balancedDisjunction_eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← exists_modularBit_intCast_iff hn hx]
    exact exists_congr fun i => by rw [hgate i]
  have hsign (x : ℤ) (hx : signedWordFits (2 ^ q) x) :
      modularBit (x : Word q) ⟨2 ^ q - 1, by omega⟩ = decide (x < 0) :=
    modularBit_sign_width hn hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hzero 0 D hD (fun i => by
      simp only [sturmRowZeroGate, Fin.val_zero, ite_true, AddressedGate.eval]
      exact hcD i)
    simpa using this
  · have := hzero 1 _ hN0 (fun i => by
      simp only [sturmRowZeroGate, Fin.val_one, one_ne_zero, ite_false, ite_true,
        AddressedGate.eval]
      exact h0 i)
    simpa using this
  · have := hzero 2 _ hN1 (fun i => by
      simp only [sturmRowZeroGate, AddressedGate.eval]
      simp only [show ((2 : Fin 3).val) = 2 from rfl, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ite_false]
      exact h1 i)
    simpa using this
  · rw [hkept _ (hb2 _ le_rfl _ (by omega)), hcD ⟨2 ^ q - 1, by omega⟩, hsign D hD]
  · rw [hkept _ (hb1 _ (by omega : 2 ^ q - 1 < 2 ^ q)).2]
    exact (h0 ⟨2 ^ q - 1, by omega⟩).trans (hsign _ hN0)
  · rw [hkept _ (hb1 _ (by omega : 2 ^ q - 1 < 2 ^ q)).1]
    exact (h1 ⟨2 ^ q - 1, by omega⟩).trans (hsign _ hN1)
  · intro k hk'
    rw [hkept _ (hb2 _ hk'.le _ (by omega))]
    exact (hc ⟨k, by omega⟩ ⟨2 ^ q - 1, by omega⟩).trans (hsign _ (hC k hk'))

end Run

end RelativizedClasses
