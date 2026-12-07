import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandOps
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelSpec
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorAtRecord

/-! # Tests selection, candidate bank: Taylor inputs and polynomial evaluation at a point

The Taylor schedules read the node record from the base of the arm state and a point record whose
three words are operands. An evaluation step stores the real numerator of the value record. -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The node record, then a point record with the three operand words. -/
def taylorRoute (q : ℕ) (s0 s1 s2 : Src) (t : ℕ) : AddressedGate :=
  if t < recordWidth q then .copy t
  else if t - recordWidth q < 2 ^ q then s0.gate q (recordWidth q) (t - recordWidth q)
  else if t - recordWidth q < 2 * 2 ^ q then s1.gate q (recordWidth q) (t - recordWidth q - 2 ^ q)
  else s2.gate q (recordWidth q) (t - recordWidth q - 2 * 2 ^ q)

/-- The base of the arm state is the node record. -/
def BaseRecord (q : ℕ) (base : ℕ → Bool) (rec : GaussianScaledPolynomial) : Prop :=
  ∀ t (h : t < recordWidth q), base t = scaledPolynomialRecordBits (q := q) rec ⟨t, h⟩

/-- Routing three valid source words gives the Gaussian fraction encoding for Taylor evaluation. -/
theorem taylorRoute_eval {q k : ℕ} {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D)
    {rec : GaussianScaledPolynomial} (hrec : BaseRecord q base rec) (val : ℕ → ℤ) {s0 s1 s2 : Src}
    (h0 : s0.ok q k) (h1 : s1.ok q k) (h2 : s2.ok q k) (a : GaussianFraction)
    (ha0 : a.real = s0.value A D val) (ha1 : a.imag = s1.value A D val)
    (ha2 : (a.denominator : ℤ) = s2.value A D val)
    (t : Fin (gaussianCoefficientCapacity q + 2 ^ q + 3 * 2 ^ q)) :
    (taylorRoute q s0 s1 s2 t.val).eval (armRead q base val k) = taylorShiftInputs rec a t := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hR : recordWidth q = gaussianCoefficientCapacity q + 2 ^ q := rfl
  unfold taylorShiftInputs LayerSchedule.carryInputs
  by_cases ht : t.val < recordWidth q
  · rw [taylorRoute, ite_eq_left ht, AddressedGate.eval]
    have ht' : t.val < (bitSource (gaussianCoefficientCapacity q + 2 ^ q)).width := ht
    rw [dite_eq_left ht']
    have := bitSource_contents (width := gaussianCoefficientCapacity q + 2 ^ q)
      (polynomialWithDenominatorBits (rec.numerator.map (gaussianWordReduction q)) rec.denominator)
      ⟨t.val, ht⟩
    refine Eq.trans ?_ this.symm
    change fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k t.val = _
    unfold fileRead
    rw [ite_eq_left ht]
    exact hrec t.val ht
  · have ht' : ¬ t.val < (bitSource (gaussianCoefficientCapacity q + 2 ^ q)).width := ht
    rw [dite_eq_right ht']
    set u := t.val - recordWidth q with hu
    have hu3 : u < 3 * 2 ^ q := by have := t.isLt; omega
    have hrow : u / 2 ^ q < 3 := by rw [Nat.div_lt_iff_lt_mul hn]; omega
    have hbit : u % 2 ^ q < 2 ^ q := Nat.mod_lt _ hn
    have hread := gaussianFractionRecordBits_at (q := q) a ⟨u / 2 ^ q, hrow⟩ ⟨u % 2 ^ q, hbit⟩
    have hidx : (⟨(u / 2 ^ q) * 2 ^ q + u % 2 ^ q, block_address_lt (⟨u / 2 ^ q, hrow⟩ : Fin 3)
        (⟨u % 2 ^ q, hbit⟩ : Fin (2 ^ q))⟩ : Fin (3 * 2 ^ q)) =
        ⟨t.val - (bitSource (gaussianCoefficientCapacity q + 2 ^ q)).width, by omega⟩ := by
      apply Fin.ext
      change (u / 2 ^ q) * 2 ^ q + u % 2 ^ q = u
      rw [Nat.mul_comm]; exact Nat.div_add_mod u (2 ^ q)
    rw [hidx] at hread
    rw [hread, taylorRoute, ite_eq_right ht]
    by_cases r0 : u < 2 ^ q
    · rw [ite_eq_left r0]
      have hd : u / 2 ^ q = 0 := Nat.div_eq_of_lt r0
      simp only [hd, gaussianFractionInputWord, ha0]
      rw [Src.gate_eval hB val s0 h0 u r0]
      congr 2
      exact (Nat.mod_eq_of_lt r0).symm
    · rw [ite_eq_right r0]
      by_cases r1 : u < 2 * 2 ^ q
      · rw [ite_eq_left r1]
        have hd : u / 2 ^ q = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        simp only [hd, gaussianFractionInputWord, ha1]
        rw [Src.gate_eval hB val s1 h1 (u - 2 ^ q) (by omega)]
        congr 2
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right r1]
        have hd : u / 2 ^ q = 2 := by
          apply Nat.div_eq_of_lt_le <;> omega
        simp only [hd, gaussianFractionInputWord, ha2]
        rw [Src.gate_eval hB val s2 h2 (u - 2 * 2 ^ q) (by omega)]
        congr 2
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt
          (by omega)]
        omega

/-- The real numerator of `P` at `x / 2 ^ c`, over the record's common denominator. -/
noncomputable def evalNumer (rec : GaussianScaledPolynomial) (d c : ℕ) (x : ℤ) : ℤ :=
  ((rec.taylorCommonDenominator (centerFraction c x) d).numerator.coeff 0).re

/-- An evaluation step: register `k` becomes `evalNumer rec d c s`. -/
abbrev evalStep (M : LayerSchedule) (q k d c : ℕ) (s : Src) : LayerSchedule :=
  wordStep M q k (taylorAtRecordSchedule q d) AddressedGate.copy
    (taylorRoute q s (.shl 0 0) (.shl 1 c))

/-- The evaluation instruction appends the exact integer evaluation numerator to the represented
file. -/
theorem evalStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D) {rec
      : GaussianScaledPolynomial}
    (hrec : BaseRecord q base rec) {val : ℕ → ℤ} {k : ℕ} (hM : ArmHolds M input q base val k)
    {d : ℕ} (c : ℕ) {s : Src} (hs : s.ok q k) (hq : 2 ≤ q) (hd : d < taylorBankHalf q)
    (hdeg : rec.numerator.natDegree ≤ d) (hval : val k = evalNumer rec d c (s.value A D val)) :
    ArmHolds (evalStep M q k d c s) input q base val (k + 1) := by
  apply wordStep_holds hM
  intro b hb
  let a := centerFraction c (s.value A D val)
  have hin : (fun t : Fin (taylorAtRecordSchedule q d).literalCount =>
      (taylorRoute q s (.shl 0 0) (.shl 1 c) t.val).eval (armRead q base val k)) =
      taylorShiftInputs rec a := by
    funext t
    exact taylorRoute_eval hB hrec val hs (s1 := .shl 0 0) (s2 := .shl 1 c) trivial trivial a rfl
      (by simp [a, centerFraction, Src.value])
      (by simp [a, centerFraction, Src.value]) t
  rw [AddressedGate.eval]
  change (taylorAtRecordSchedule q d).contents _ (taylorAtRecordSchedule q d).depth b = _
  rw [hin]
  have h := taylorAtRecordSchedule_eval hq hd rec a hdeg ⟨b, by omega⟩
  rw [LayerSchedule.eval_eq_contents] at h
  refine h.trans ?_
  have h0 := gaussianFractionRecordBits_at (q := q) ((rec.taylorCommonDenominator a d).readCoeff 0)
    ⟨0, by decide⟩ ⟨b, hb⟩
  simp only [Nat.zero_mul, Nat.zero_add] at h0
  refine h0.trans ?_
  rw [hval]
  rfl

end RelativizedClasses
