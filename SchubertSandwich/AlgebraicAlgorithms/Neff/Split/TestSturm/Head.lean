import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Row
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.LogicRun1

/-! # Tests layer: the head stage of a Sturm arm and the compact record

For a pair loaded as `remainderPairBits p r`, the head arm `sturmHeadArm q m` returns the zero tests
and the sign bits of `p.coeff 0` and of `∑_{i<m} p.coeff i`, and keeps every input bit (in
particular the sign bit of any coefficient word of `p`).

`SturmArmData.ofOut q addr out` reads the arm data from any bit array through an address map; its
compact record is the array read through `addr`.
-/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Literal count of a loaded pair. -/
abbrev sturmPairLiterals (q : ℕ) : ℕ := 2 * (2 ^ q * 2 ^ q)

/-- The first `m` coefficient words of the first polynomial. -/
def sturmHeadSumGate (q m blk i : ℕ) : AddressedGate :=
  if blk < m then .copy (blk * 2 ^ q + i) else .constant false

/-- The sum of the first `m` words in front, the input kept behind it. -/
abbrev sturmHeadStage (q m : ℕ) : LayerSchedule :=
  (bitSource (sturmPairLiterals q)).extendWith (wordSumSchedule q)
    (wordSumRoute q (sturmHeadSumGate q m))

/-- Zero tests: block `0` the word `0` of the first polynomial, block `1` the sum. -/
def sturmHeadZeroGate (q blk i : ℕ) : AddressedGate :=
  if blk = 0 then .copy ((wordSumSchedule q).width + i) else .copy i

/-- The head arm. -/
abbrev sturmHeadArm (q m : ℕ) : LayerSchedule :=
  (sturmHeadStage q m).extendWith ((balancedDisjunction q).replicate 2)
    (blockRoute (balancedDisjunction q).width (balancedDisjunction q).literalCount
      (sturmHeadZeroGate q))

/-- Input bits of the first polynomial. -/
theorem remainderPairBits_first {q : ℕ} (p r : ℤ[X]) (i b : Fin (2 ^ q)) :
    (bitSource (sturmPairLiterals q)).contents (remainderPairBits p r) 0 (i.val * 2 ^ q + b.val) =
      modularBit ((p.coeff i.val : ℤ) : Word q) b := by
  unfold remainderPairBits
  have h := bitSource_carryInputs_first (polynomialPrefixBits (p.map (Int.castRingHom (Word q))))
    (polynomialPrefixBits (r.map (Int.castRingHom (Word q)))) (polynomialPrefixAddress i b)
  rw [polynomialPrefixBits_at, coeff_map] at h
  exact h

private theorem wordSum_width_ge (q : ℕ) : 2 ^ q ≤ (wordSumSchedule q).width := by
  have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
  exact this ▸ (wordSumSchedule q).resultCount_le

/-- The head stage: the sum in front, input bit `k` at `(wordSumSchedule q).width + k`. -/
theorem sturmHeadStage_run {q m : ℕ} (hm : m ≤ 2 ^ q) (p r : ℤ[X]) :
    let S := sturmHeadStage q m
    (∀ i : Fin (2 ^ q), S.contents (remainderPairBits p r) S.depth i.val =
      modularBit (((∑ k ∈ Finset.range m, p.coeff k : ℤ)) : Word q) i) ∧
    ∀ (w b : Fin (2 ^ q)), S.contents (remainderPairBits p r) S.depth
      ((wordSumSchedule q).width + (w.val * 2 ^ q + b.val)) = modularBit ((p.coeff w.val : ℤ)
        : Word q) b := by
  intro S
  let read := (bitSource (sturmPairLiterals q)).contents (remainderPairBits p r) 0
  constructor
  · intro i
    have hw : i.val < (wordSumSchedule q).width := i.isLt.trans_le (wordSum_width_ge q)
    change ((bitSource (sturmPairLiterals q)).extendWith (wordSumSchedule q)
      (wordSumRoute q (sturmHeadSumGate q m))).contents _ _ i.val = _
    rw [LayerSchedule.extendWith_core _ _ _ _ hw]
    let values : ℕ → Word q := fun k => if k < m then ((p.coeff k : ℤ) : Word q) else 0
    rw [wordSum_routed (sturmHeadSumGate q m) read values ?_ i]
    · congr 1
      have hsplit : ∑ k ∈ Finset.range (2 ^ q), values k = ∑ k ∈ Finset.range m, values k := by
        symm
        apply Finset.sum_subset
        · intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
        · intro k _ hk
          simp only [Finset.mem_range] at hk
          simp only [values, hk, ↓reduceIte]
      rw [hsplit, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [values, Finset.mem_range.mp hk, ↓reduceIte]
    · intro blk bit
      unfold sturmHeadSumGate values
      by_cases hb : blk.val < m
      · rw [ite_eq_left hb, ite_eq_left hb, AddressedGate.eval]
        exact remainderPairBits_first p r blk bit
      · rw [ite_eq_right hb, ite_eq_right hb, AddressedGate.eval]
        simp [modularBit]
  · intro w b
    have hk : w.val * 2 ^ q + b.val < (bitSource (sturmPairLiterals q)).width := by
      have := block_address_lt w b
      change _ < 2 * (2 ^ q * 2 ^ q)
      omega
    change ((bitSource (sturmPairLiterals q)).extendWith (wordSumSchedule q)
      (wordSumRoute q (sturmHeadSumGate q m))).contents _ _ _ = _
    rw [LayerSchedule.extendWith_kept _ _ _ _ hk]
    exact remainderPairBits_first p r w b

/-- The head arm: zero tests of `p.coeff 0` (at `0`) and of the sum (at `2 ^ q`), and the sign
bit of every coefficient word and of the sum. -/
theorem sturmHeadArm_run {q m : ℕ} (hm : m ≤ 2 ^ q) (p r : ℤ[X])
    (h0 : signedWordFits (2 ^ q) (p.coeff 0))
    (h1 : signedWordFits (2 ^ q) (∑ k ∈ Finset.range m, p.coeff k)) :
    let R := sturmHeadArm q m
    let out := R.contents (remainderPairBits p r) R.depth
    out 0 = decide (p.coeff 0 ≠ 0) ∧
      out (2 ^ q) = decide ((∑ k ∈ Finset.range m, p.coeff k) ≠ 0) ∧
      out (2 * 2 ^ q + (2 ^ q - 1)) = decide ((∑ k ∈ Finset.range m, p.coeff k) < 0) ∧
      ∀ w < 2 ^ q, signedWordFits (2 ^ q) (p.coeff w) →
        out (2 * 2 ^ q + ((wordSumSchedule q).width + (w * 2 ^ q + (2 ^ q - 1)))) =
          decide (p.coeff w < 0) := by
  intro R out
  let S := sturmHeadStage q m
  let sout := S.contents (remainderPairBits p r) S.depth
  let Z := balancedDisjunction q
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  obtain ⟨hsum, hin⟩ := sturmHeadStage_run hm p r
  have hSw : (wordSumSchedule q).width + sturmPairLiterals q ≤ S.width := le_max_right _ _
  have hkept (k : ℕ) (hk' : k < S.width) : out (2 * 2 ^ q + k) = sout k :=
    LayerSchedule.extendWith_kept _ _ _ _ hk'
  have hzero (blk : Fin 2) (x : ℤ) (hx : signedWordFits (2 ^ q) x)
      (hgate : ∀ i : Fin (2 ^ q), (sturmHeadZeroGate q blk.val i.val).eval sout =
        modularBit (x : Word q) i) :
      out (blk.val * 2 ^ q) = decide (x ≠ 0) := by
    let z0 : Fin Z.width := ⟨0, hn⟩
    have hk' : blk.val * 2 ^ q + z0.val < (Z.replicate 2).width :=
      block_address_lt blk z0
    have e : blk.val * 2 ^ q = blk.val * Z.width + z0.val := by simp [Z, z0]
    change (S.extendWith (Z.replicate 2) _).contents _ _ (blk.val * 2 ^ q) = _
    rw [e, LayerSchedule.extendWith_core _ _ _ _ hk', replicate_blockRoute Z _ sout blk z0]
    have hev := Z.eval_eq_contents (fun i => (sturmHeadZeroGate q blk.val i.val).eval sout) 0
    change _ = Z.contents _ Z.depth z0.val at hev
    rw [← hev, balancedDisjunction_eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← exists_modularBit_intCast_iff hn hx]
    exact exists_congr fun i => by rw [hgate i]
  have hsign (x : ℤ) (hx : signedWordFits (2 ^ q) x) :
      modularBit (x : Word q) ⟨2 ^ q - 1, by omega⟩ = decide (x < 0) :=
    modularBit_sign_width hn hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hzero 0 _ h0 (fun i => by
      simp only [sturmHeadZeroGate, Fin.val_zero, ite_true, AddressedGate.eval]
      have h := hin ⟨0, hn⟩ i
      rw [show (⟨0, hn⟩ : Fin (2 ^ q)).val * 2 ^ q + i.val = i.val by simp] at h
      exact h)
    simpa using this
  · have := hzero 1 _ h1 (fun i => by
      simp only [sturmHeadZeroGate, Fin.val_one, one_ne_zero, ite_false, AddressedGate.eval]
      exact hsum i)
    simpa using this
  · have hlt : 2 ^ q - 1 < S.width := by
      have := wordSum_width_ge q
      omega
    rw [hkept _ hlt]
    exact (hsum ⟨2 ^ q - 1, by omega⟩).trans (hsign _ h1)
  · intro w hw hfit
    have hlt : (wordSumSchedule q).width + (w * 2 ^ q + (2 ^ q - 1)) < S.width := by
      have := block_address_lt (⟨w, hw⟩ : Fin (2 ^ q)) (⟨2 ^ q - 1, by omega⟩ : Fin (2 ^ q))
      change (wordSumSchedule q).width + 2 * (2 ^ q * 2 ^ q) ≤ S.width at hSw
      have : w * 2 ^ q + (2 ^ q - 1) < 2 * (2 ^ q * 2 ^ q) := by
        change w * 2 ^ q + (2 ^ q - 1) < 2 ^ q * 2 ^ q at this
        omega
      omega
    rw [hkept _ hlt]
    exact (hin ⟨w, hw⟩ ⟨2 ^ q - 1, by omega⟩).trans (hsign _ hfit)

/-! ## Arm data read through an address map -/

namespace SturmArmData

/-- The arm data stored in `out` at the addresses `addr w` of the compact record positions `w`. -/
def ofOut (q : ℕ) (addr : ℕ → ℕ) (out : ℕ → Bool) : SturmArmData where
  zD j := out (addr (j * sturmRowLen q + 0))
  tD j := out (addr (j * sturmRowLen q + 1))
  zN t j := out (addr (j * sturmRowLen q + (2 + t)))
  tN t j := out (addr (j * sturmRowLen q + (4 + t)))
  tC j k := out (addr (j * sturmRowLen q + (6 + k)))
  zP t := out (addr (2 ^ q * sturmRowLen q + t))
  tP t := out (addr (2 ^ q * sturmRowLen q + (2 + t)))
  lc := out (addr (2 ^ q * sturmRowLen q + 4))

/-- Reading the compact record returns the corresponding addressed bit of the source registers. -/
theorem read_ofOut (q : ℕ) (addr : ℕ → ℕ) (out : ℕ → Bool) {w : ℕ} (hw : w < sturmArmLiterals q) :
    (ofOut q addr out).read q w = out (addr w) := by
  have hR : 0 < sturmRowLen q := by positivity
  by_cases hrow : w < 2 ^ q * sturmRowLen q
  · have hj : w / sturmRowLen q < 2 ^ q := (Nat.div_lt_iff_lt_mul hR).mpr hrow
    have hc : w % sturmRowLen q < sturmRowLen q := Nat.mod_lt _ hR
    have he : w = w / sturmRowLen q * sturmRowLen q + w % sturmRowLen q := (Nat.div_add_mod'
      w _).symm
    set j := w / sturmRowLen q
    set c := w % sturmRowLen q
    rw [he, (ofOut q addr out).read_row hj hc]
    by_cases h0 : c = 0
    · rw [ite_eq_left h0, h0]; rfl
    by_cases h1 : c = 1
    · rw [ite_eq_right h0, ite_eq_left h1, h1]; rfl
    by_cases h2 : c = 2
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, h2]; rfl
    by_cases h3 : c = 3
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3]; rfl
    by_cases h4 : c = 4
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
      h4]; rfl
    by_cases h5 : c = 5
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        ite_eq_left h5, h5]; rfl
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
      ite_eq_right h5]
    change out (addr (j * sturmRowLen q + (6 + (c - 6)))) = _
    rw [show 6 + (c - 6) = c by omega]
  · have hc : w - 2 ^ q * sturmRowLen q < 5 := by
      change w < 2 ^ q * sturmRowLen q + 5 at hw
      omega
    have he : w = 2 ^ q * sturmRowLen q + (w - 2 ^ q * sturmRowLen q) := by omega
    set c := w - 2 ^ q * sturmRowLen q
    rw [he, read_head]
    by_cases h0 : c = 0
    · rw [ite_eq_left h0, h0]; rfl
    by_cases h1 : c = 1
    · rw [ite_eq_right h0, ite_eq_left h1, h1]; rfl
    by_cases h2 : c = 2
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, h2]; rfl
    by_cases h3 : c = 3
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3]; rfl
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      show c = 4 by omega]
    rfl

end SturmArmData

end RelativizedClasses
