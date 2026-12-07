import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandEval
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Candidate
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorShiftCorrect
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.IntegerComponents

/-! # Tests selection, candidate bank: the root step

The node record is translated by `i · 2 ^ E` (Taylor shift); its integer component pair `(U, V)`
feeds two remainder candidates (degrees `j` and `j + 1`) and a copy of `U`. Six registers are kept:
the flag at `j`, the two top numerator coefficients at `j`, the flag at `j + 1` and the two top
coefficients of the row of degree `j + 1` (for `j + 1 = d`, the row `U` itself). -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The remainder candidate at degree `j` for the pair of degrees `(d, d - 1)`. -/
abbrev rcSchedule (q d j : ℕ) : LayerSchedule := remainderCandidateSchedule q (2 * d) d (d - 1) j

/-- Two candidates and a copy of the pair, side by side. -/
abbrev rcTriple (q d j : ℕ) : LayerSchedule :=
  (rcSchedule q d j).parallelPair
    ((rcSchedule q d (j + 1)).parallelPair (bitSource (2 * (2 ^ q * 2 ^ q))))

/-- Translate, then run the triple on the integer component pair. -/
abbrev rootCore (q d j : ℕ) : LayerSchedule :=
  (taylorShiftSchedule q d).routeInto (rcTriple q d j) AddressedGate.copy

/-- The six kept registers, by register and bit. -/
def rootSelReg (n d j R1 R2 reg b : ℕ) : AddressedGate :=
  if reg = 0 then (if b = 0 then .copy 0 else .constant false)
  else if reg = 1 then (if j = 0 then .constant false else .copy (n + ((j - 1) * n + b)))
  else if reg = 2 then .copy (n + (j * n + b))
  else if reg = 3 then
    (if b = 0 then (if j + 1 = d then .constant true else .copy R1) else .constant false)
  else if reg = 4 then
    (if j + 1 = d then .copy (R1 + (R2 + ((d - 1) * n + b))) else .copy (R1 + (n + (j * n + b))))
  else
    (if j + 1 = d then .copy (R1 + (R2 + (d * n + b))) else .copy (R1 + (n + ((j + 1) * n + b))))

/-- The six kept registers. -/
def rootSel (q d j R1 R2 w : ℕ) : AddressedGate :=
  rootSelReg (2 ^ q) d j R1 R2 (w / 2 ^ q) (w % 2 ^ q)

/-- A register and bit index select the corresponding root readout gate. -/
theorem rootSel_at (q d j R1 R2 r b : ℕ) (hb : b < 2 ^ q) :
    rootSel q d j R1 R2 (r * 2 ^ q + b) = rootSelReg (2 ^ q) d j R1 R2 r b := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have e1 : (r * 2 ^ q + b) / 2 ^ q = r := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
  have e2 : (r * 2 ^ q + b) % 2 ^ q = b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  rw [rootSel, e1, e2]

section
variable (n d j R1 R2 b : ℕ)
/-- The first output word holds the low validity bit of the first row. -/
theorem rootSelReg_0 : rootSelReg n d j R1 R2 0 b = if b = 0 then .copy 0 else .constant false := by
  simp [rootSelReg]
/-- The second output word is the first row's preceding coefficient, or zero at row zero. -/
theorem rootSelReg_1 : rootSelReg n d j R1 R2 1 b =
    if j = 0 then .constant false else .copy (n + ((j - 1) * n + b)) := by
  simp [rootSelReg]
/-- The third output word is the first row's leading coefficient slot. -/
theorem rootSelReg_2 : rootSelReg n d j R1 R2 2 b = .copy (n + (j * n + b)) := by
  simp [rootSelReg]
/-- The fourth word flags a usable second row or the original leading row. -/
theorem rootSelReg_3 : rootSelReg n d j R1 R2 3 b =
    if b = 0 then (if j + 1 = d then .constant true else .copy R1) else .constant false := by
  simp [rootSelReg]
/-- The fifth word reads the second row's next-to-leading slot, using the original row at the
top. -/
theorem rootSelReg_4 : rootSelReg n d j R1 R2 4 b =
    if j + 1 = d then .copy (R1 + (R2 + ((d - 1) * n + b))) else .copy (R1 + (n +
      (j * n + b))) := by
  simp [rootSelReg]
/-- The sixth word reads the second row's leading slot, using the original leading coefficient at
the top. -/
theorem rootSelReg_5 : rootSelReg n d j R1 R2 5 b =
    if j + 1 = d then .copy (R1 + (R2 + (d * n + b))) else .copy (R1 + (n + ((j + 1) * n +
      b))) := by
  simp [rootSelReg]
end

/-- The root step. -/
abbrev rootStep (M : LayerSchedule) (q k d j Ep Em : ℕ) : LayerSchedule :=
  fileStep M (recordWidth q + k * 2 ^ q) (2 ^ q) 6 (rootCore q d j)
    (rootSel q d j (rcSchedule q d j).resultCount (rcSchedule q d (j + 1)).resultCount)
    (taylorRoute q (.shl 0 0) (.shl 1 Ep) (.shl 1 Em))

/-- The translation point `i · 2 ^ Ep / 2 ^ Em`. -/
def shiftPoint (Ep Em : ℕ) : GaussianFraction := ⟨0, 2 ^ Ep, 2 ^ Em, Nat.two_pow_pos Em⟩

/-- The translated record. -/
noncomputable abbrev shiftRecord (rec : GaussianScaledPolynomial) (d Ep Em : ℕ)
    : GaussianScaledPolynomial :=
  rec.taylorCommonDenominator (shiftPoint Ep Em) d

/-- The two integer components of the translated record. -/
noncomputable abbrev shiftComp (rec : GaussianScaledPolynomial) (d Ep Em : ℕ) (imag : Bool)
    : ℤ[X] :=
  (shiftRecord rec d Ep Em).integerComponentNumerator imag d

private theorem remainderPairBits_low {q : ℕ} (U V : ℤ[X]) (i b : ℕ) (hi : i < 2 ^ q)
    (hb : b < 2 ^ q) :
    remainderPairBits (q := q) U V ⟨i * 2 ^ q + b, by
      have : (i + 1) * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul] at this; omega⟩ = modularBit ((U.coeff i : ℤ) : Word q) ⟨b, hb⟩ := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hlt : i * 2 ^ q + b < 2 ^ q * 2 ^ q := by
    have : (i + 1) * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at this; omega
  unfold remainderPairBits carryInputs polynomialPrefixBits
  rw [dite_eq_left hlt]
  have e1 : (i * 2 ^ q + b) / 2 ^ q = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
  have e2 : (i * 2 ^ q + b) % 2 ^ q = b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [e1, e2, coeff_map, eq_intCast]

/-- The parallel pair has the first branch's input count. -/
theorem candPair_literalCount (a b : LayerSchedule) : (a.parallelPair b).literalCount
    = a.literalCount :=
  rfl

/-- The two result blocks add to the parallel pair's output count. -/
theorem candPair_resultCount (a b : LayerSchedule) :
    (a.parallelPair b).resultCount = a.resultCount + b.resultCount :=
  rfl

/-- Width of the shared pair input. -/
abbrev pairWidth (q : ℕ) : ℕ := 2 * (2 ^ q * 2 ^ q)

/-- The remainder calculation reads one pair of polynomial records. -/
theorem rcSchedule_literalCount (q d i : ℕ) : (rcSchedule q d i).literalCount = pairWidth q := rfl

/-- The remainder calculation returns a flag word and the numerator polynomial words. -/
theorem rcSchedule_resultCount (q d i : ℕ) :
    (rcSchedule q d i).resultCount = 2 ^ q + 2 ^ q * 2 ^ q := rfl

/-- The first block holds the requested remainder row's flag and coefficient words. -/
theorem rcTriple_left (q d j : ℕ) (RP : Fin (pairWidth q) → Bool) (w : ℕ)
    (hw : w < (rcSchedule q d j).resultCount) :
    (rcTriple q d j).contents RP (rcTriple q d j).depth w =
      (rcSchedule q d j).contents RP (rcSchedule q d j).depth w := by
  have hl1 : ((rcSchedule q d (j + 1)).parallelPair (bitSource (pairWidth q))).literalCount =
      (rcSchedule q d j).literalCount :=
    (candPair_literalCount _ _).trans ((rcSchedule_literalCount q d (j + 1)).trans
      (rcSchedule_literalCount q d j).symm)
  have h := LayerSchedule.parallelPair_left (a := rcSchedule q d j)
    (b := (rcSchedule q d (j + 1)).parallelPair (bitSource (pairWidth q))) hl1 RP ⟨w, hw⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
  exact h

/-- The second block combines the following remainder row with the retained input pair. -/
theorem rcTriple_inner (q d j : ℕ) (RP : Fin (pairWidth q) → Bool) (w : ℕ)
    (hw : w < ((rcSchedule q d (j + 1)).parallelPair (bitSource (pairWidth q))).resultCount) :
    (rcTriple q d j).contents RP (rcTriple q d j).depth ((rcSchedule q d j).resultCount + w) =
      ((rcSchedule q d (j + 1)).parallelPair (bitSource (pairWidth q))).contents RP
        ((rcSchedule q d (j + 1)).parallelPair (bitSource (pairWidth q))).depth w := by
  have hl1 : ((rcSchedule q d (j + 1)).parallelPair (bitSource (pairWidth q))).literalCount =
      (rcSchedule q d j).literalCount :=
    (candPair_literalCount _ _).trans ((rcSchedule_literalCount q d (j + 1)).trans
      (rcSchedule_literalCount q d j).symm)
  have h := LayerSchedule.parallelPair_right (a := rcSchedule q d j)
    (b := (rcSchedule q d (j + 1)).parallelPair (bitSource (pairWidth q))) hl1 RP ⟨w, hw⟩
  have hRP : RP ∘ Fin.cast hl1 = RP := by
    funext t; rfl
  rw [hRP, LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
  exact h

/-- The remainder row of the next degree follows the first row in the triple schedule. -/
theorem rcTriple_mid (q d j : ℕ) (RP : Fin (pairWidth q) → Bool) (w : ℕ)
    (hw : w < (rcSchedule q d (j + 1)).resultCount) :
    (rcTriple q d j).contents RP (rcTriple q d j).depth ((rcSchedule q d j).resultCount + w) =
      (rcSchedule q d (j + 1)).contents RP (rcSchedule q d (j + 1)).depth w := by
  rw [rcTriple_inner q d j RP w (by rw [candPair_resultCount]; omega)]
  have hl23 : (bitSource (pairWidth q)).literalCount = (rcSchedule q d (j + 1)).literalCount :=
    (rcSchedule_literalCount q d (j + 1)).symm
  have h := LayerSchedule.parallelPair_left (a := rcSchedule q d (j + 1)) (b := bitSource
    (pairWidth q))
    hl23 RP ⟨w, hw⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
  exact h

/-- The triple schedule retains the original polynomial pair as its last block. -/
theorem rcTriple_right (q d j : ℕ) (RP : Fin (pairWidth q) → Bool) (t : ℕ) (ht : t < pairWidth q) :
    (rcTriple q d j).contents RP (rcTriple q d j).depth
      ((rcSchedule q d j).resultCount + ((rcSchedule q d (j + 1)).resultCount + t)) = RP ⟨t,
        ht⟩ := by
  have hA3 : (bitSource (pairWidth q)).resultCount = pairWidth q := rfl
  rw [rcTriple_inner q d j RP _ (by rw [candPair_resultCount, hA3]; omega)]
  have hl23 : (bitSource (pairWidth q)).literalCount = (rcSchedule q d (j + 1)).literalCount :=
    (rcSchedule_literalCount q d (j + 1)).symm
  have h := LayerSchedule.parallelPair_right (a := rcSchedule q d (j + 1)) (b := bitSource
    (pairWidth q))
    hl23 RP ⟨t, ht⟩
  have hRP : RP ∘ Fin.cast hl23 = RP := by
    funext t; rfl
  rw [hRP, LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
  refine h.trans ?_
  exact bitSource_contents _ ⟨t, ht⟩

/-- The homogeneous shift record has numerator degree at most the requested degree bound. -/
theorem shiftRecord_natDegree_le (rec : GaussianScaledPolynomial) (d Ep Em : ℕ) :
    (shiftRecord rec d Ep Em).numerator.natDegree ≤ d := by
  rw [shiftRecord]
  unfold GaussianScaledPolynomial.taylorCommonDenominator
  exact (natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- The translation feeds the component pair to the triple. -/
theorem rootCore_read {q : ℕ} {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D)
    {rec : GaussianScaledPolynomial} (hrec : BaseRecord q base rec) (val : ℕ → ℤ) (k : ℕ)
    {d j Ep Em : ℕ} (hq : 2 ≤ q) (hd : d < taylorBankHalf q) (hdeg : rec.numerator.natDegree ≤ d) :
    (rootCore q d j).contents
      (fun t => (taylorRoute q (.shl 0 0) (.shl 1 Ep) (.shl 1 Em) t.val).eval
        (fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k))
      (rootCore q d j).depth =
      (rcTriple q d j).contents (remainderPairBits (q := q) (shiftComp rec d Ep Em false)
        (shiftComp rec d Ep Em true)) (rcTriple q d j).depth := by
  have hinT : (fun t : Fin (rootCore q d j).literalCount =>
      (taylorRoute q (.shl 0 0) (.shl 1 Ep) (.shl 1 Em) t.val).eval
        (fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k)) =
      taylorShiftInputs (q := q) rec (shiftPoint Ep Em) := by
    funext t
    exact taylorRoute_eval hB hrec val (s0 := .shl 0 0) (s1 := .shl 1 Ep) (s2 := .shl 1 Em) trivial
      trivial trivial (shiftPoint Ep Em) (by simp [shiftPoint, Src.value])
      (by simp [shiftPoint, Src.value]) (by simp [shiftPoint, Src.value]) t
  have hpair : (fun t : Fin (rcTriple q d j).literalCount =>
      (AddressedGate.copy t.val).eval ((taylorShiftSchedule q d).contents
        (taylorShiftInputs (q := q) rec (shiftPoint Ep Em)) (taylorShiftSchedule q d).depth)) =
      remainderPairBits (q := q) (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true) := by
    funext t
    have ht : t.val < gaussianCoefficientCapacity q := t.isLt
    rw [AddressedGate.eval]
    have h := taylorShiftSchedule_eval hq hd rec (shiftPoint Ep Em) hdeg
      ((⟨t.val, ht⟩ : Fin (gaussianCoefficientCapacity q)).castLE (Nat.le_add_right _ _))
    rw [LayerSchedule.eval_eq_contents] at h
    dsimp only at h
    refine h.trans ?_
    have hg := congrFun (gaussianPolynomialBits_integerComponents (q := q) (shiftRecord rec d Ep Em)
      (shiftRecord_natDegree_le rec d Ep Em)) ⟨t.val, ht⟩
    exact (polynomialWithDenominatorBits_numerator _ _ ⟨t.val, ht⟩).trans hg
  rw [hinT, LayerSchedule.routeInto_contents]
  change (rcTriple q d j).contents (fun t => (AddressedGate.copy t.val).eval
    ((taylorShiftSchedule q d).contents (taylorShiftInputs (q := q) rec (shiftPoint Ep Em))
      (taylorShiftSchedule q d).depth)) (rcTriple q d j).depth = _
  rw [hpair]

/-- The root instruction appends row flags and coefficients satisfying the quotient-root
specification. -/
theorem rootStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D) {rec
      : GaussianScaledPolynomial}
    (hrec : BaseRecord q base rec) {val : ℕ → ℤ} {k : ℕ} (hM : ArmHolds M input q base val k)
    {d j Ep Em : ℕ} (hq : 2 ≤ q) (hd : d < taylorBankHalf q) (hdeg : rec.numerator.natDegree ≤ d)
    (hsize : 2 * d + 2 ≤ 2 ^ q) (hj : j + 1 ≤ d)
    (hU : (shiftComp rec d Ep Em false).natDegree = d)
    (hV : (shiftComp rec d Ep Em true).natDegree = d - 1)
    (hfit : ∀ i, signedWordFits (2 ^ q)
      (integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true) i
        (2 * d)).det)
    (h0 : val k = if (integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d
      Ep Em true)
      j (2 * d)).det ≠ 0 then 1 else 0)
    (h1 : val (k + 1) = if j = 0 then 0 else (integerRemainderNumerator (shiftComp rec d Ep
      Em false)
      (shiftComp rec d Ep Em true) j (2 * d)).coeff (j - 1))
    (h2 : val (k + 2) = (integerRemainderNumerator (shiftComp rec d Ep Em false)
      (shiftComp rec d Ep Em true) j (2 * d)).coeff j)
    (h3 : val (k + 3) = if j + 1 = d then 1 else
      if (integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true)
        (j + 1) (2 * d)).det ≠ 0 then 1 else 0)
    (h4 : val (k + 4) = if j + 1 = d then (shiftComp rec d Ep Em false).coeff (d - 1) else
      (integerRemainderNumerator (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true)
        (j + 1) (2 * d)).coeff j)
    (h5 : val (k + 5) = if j + 1 = d then (shiftComp rec d Ep Em false).coeff d else
      (integerRemainderNumerator (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true)
        (j + 1) (2 * d)).coeff (j + 1)) :
    ArmHolds (rootStep M q k d j Ep Em) input q base val (k + 6) := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  set U := shiftComp rec d Ep Em false with hUdef
  set V := shiftComp rec d Ep Em true with hVdef
  have hcoreF := rootCore_read hB hrec val k (j := j) (Ep := Ep) (Em := Em) hq hd hdeg
  rw [← hUdef, ← hVdef] at hcoreF
  have hres (i : ℕ) : (rcSchedule q d i).resultCount = 2 ^ q + 2 ^ q * 2 ^ q :=
    rcSchedule_resultCount q d i
  -- the candidate facts
  have hUd : U.natDegree = d := hU
  have hVd : V.natDegree = d - 1 := hV
  have run (i : ℕ) (hi : i ≤ d - 1) := by
    have h := remainderCandidateSchedule_run (q := q) (size := 2 * d) (by omega) (by omega) U V i
      (by rw [hUd, hVd]; omega) (by rw [hUd]; omega) (by rw [hVd]; exact hi) (hfit i)
    rw [hUd, hVd] at h
    exact h
  have hcoef (i : ℕ) (hi : i ≤ d - 1) (c b : ℕ) (hc : c + 1 < 2 ^ q) (hb : b < 2 ^ q) :
      (rcSchedule q d i).contents (remainderPairBits (q := q) U V) (rcSchedule q d i).depth (2 ^ q +
        (c * 2 ^ q + b)) =
        modularBit (((integerRemainderNumerator U V i (2 * d)).coeff c : ℤ) : Word q) ⟨b, hb⟩ := by
    have h := (run i hi).2 ⟨c, by omega⟩ ⟨b, hb⟩
    rw [ite_eq_right (by change ¬ c = 2 ^ q - 1; omega)] at h
    exact h
  have hflag (i : ℕ) (hi : i ≤ d - 1) :
      (rcSchedule q d i).contents (remainderPairBits (q := q) U V) (rcSchedule q d i).depth 0 =
        decide ((integerRemainderFrame U V i (2 * d)).det ≠ 0) := (run i hi).1
  have hwf (i : ℕ) (b : ℕ) (hb : b < 2 ^ q) :
      wordFile q val i b = modularBit ((val i : ℤ) : Word q) ⟨b, hb⟩ := by
    rw [wordFile, dite_eq_left hb]
  apply fileStep_holds hM rfl hn 6
  intro r hr b hb
  unfold stepValue
  rw [hcoreF, hwf _ b hb, rootSel_at q d j _ _ r b hb]
  have hcl (c : ℕ) (hc : c + 1 < 2 ^ q) : 2 ^ q + (c * 2 ^ q + b) < 2 ^ q + 2 ^ q * 2 ^ q := by
    have : (c + 1) * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this; omega
  have hjn : j + 2 < 2 ^ q := by omega
  interval_cases r
  · -- flag at j
    rw [show k + 0 = k from rfl, h0, wordFile_flag, rootSelReg_0]
    by_cases b0 : b = 0
    · subst b0
      rw [ite_eq_left rfl, AddressedGate.eval, rcTriple_left q d j _ 0 (by rw [hres]; omega),
        hflag j (by omega)]
      simp
    · rw [ite_eq_right b0, AddressedGate.eval]
      simp [b0]
  · -- the coefficient below the top at j
    rw [h1, rootSelReg_1]
    by_cases j0 : j = 0
    · rw [ite_eq_left j0, ite_eq_left j0, AddressedGate.eval]
      simp [modularBit]
    · rw [ite_eq_right j0, ite_eq_right j0, AddressedGate.eval,
        rcTriple_left q d j _ _ (by rw [hres]; exact hcl (j - 1) (by omega)), hcoef j (by omega)
          (j - 1) b (by omega) hb]
  · -- the top coefficient at j
    rw [h2, rootSelReg_2, AddressedGate.eval, rcTriple_left q d j _ _ (by
      rw [hres]; exact hcl j (by omega)),
      hcoef j (by omega) j b (by omega) hb]
  · -- flag at j + 1
    rw [h3, rootSelReg_3]
    by_cases hjd : j + 1 = d
    · rw [ite_eq_left hjd, ite_eq_left hjd, Int.cast_one, modularBit_one]
      by_cases b0 : b = 0
      · subst b0
        rw [ite_eq_left rfl, AddressedGate.eval]
        simp
      · rw [ite_eq_right b0, AddressedGate.eval]
        simp [b0]
    · rw [ite_eq_right hjd, ite_eq_right hjd, wordFile_flag]
      by_cases b0 : b = 0
      · subst b0
        rw [ite_eq_left rfl, AddressedGate.eval]
        have h := rcTriple_mid q d j (remainderPairBits (q := q) U V) 0 (by rw [hres]; omega)
        rw [Nat.add_zero] at h
        rw [h, hflag (j + 1) (by omega)]
        simp
      · rw [ite_eq_right b0, AddressedGate.eval]
        simp [b0]
  · -- second row, coefficient j
    rw [h4, rootSelReg_4]
    by_cases hjd : j + 1 = d
    · rw [ite_eq_left hjd, ite_eq_left hjd, AddressedGate.eval]
      have hlt : (d - 1) * 2 ^ q + b < 2 * (2 ^ q * 2 ^ q) := by
        have : d * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
        have : (d - 1) * 2 ^ q + 2 ^ q = d * 2 ^ q := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      rw [rcTriple_right q d j _ _ hlt]
      exact remainderPairBits_low U V (d - 1) b (by omega) hb
    · rw [ite_eq_right hjd, ite_eq_right hjd, AddressedGate.eval,
        rcTriple_mid q d j _ _ (by rw [hres]; exact hcl j (by omega)), hcoef (j + 1) (by omega) j b
          (by omega) hb]
  · -- second row, top coefficient
    rw [h5, rootSelReg_5]
    by_cases hjd : j + 1 = d
    · rw [ite_eq_left hjd, ite_eq_left hjd, AddressedGate.eval]
      have hlt : d * 2 ^ q + b < 2 * (2 ^ q * 2 ^ q) := by
        have : (d + 1) * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega
      rw [rcTriple_right q d j _ _ hlt]
      exact remainderPairBits_low U V d b (by omega) hb
    · rw [ite_eq_right hjd, ite_eq_right hjd, AddressedGate.eval,
        rcTriple_mid q d j _ _ (by rw [hres]; exact hcl (j + 1) (by omega)), hcoef (j + 1)
          (by omega) (j + 1) b (by omega) hb]

end RelativizedClasses
