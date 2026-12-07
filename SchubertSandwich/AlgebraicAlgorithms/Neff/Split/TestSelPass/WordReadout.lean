import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Ideal

/-! # Tests selection, pass block: stage induction and the shared gate lemmas

`D.Holds s E`: the first `E` registers of `s` on the input `D.ideal` are those of `D.ideal`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-! ## Word bits -/

/-- Reading a fitting natural in a pass word gives its original binary bit. -/
theorem passWB_natCast {q k : ℕ} (hk : k < 2 ^ (2 ^ q)) (b : ℕ) :
    passWB ((k : ℕ) : PassWord q) b = k.testBit b := by
  unfold passWB
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

/-- A fitting natural cast through the integers preserves its bit in a pass word. -/
theorem passWB_intNat {q k : ℕ} (hk : k < 2 ^ (2 ^ q)) (b : ℕ) :
    passWB (((k : ℤ)) : PassWord q) b = k.testBit b := by
  rw [Int.cast_natCast]
  exact passWB_natCast hk b

/-- Every bit of the zero pass word is clear. -/
theorem passWB_zero (q b : ℕ) : passWB (0 : PassWord q) b = false := by
  unfold passWB
  rw [ZMod.val_zero, Nat.zero_testBit]

/-- The pass word of a fitting power of two has only its exponent bit set. -/
theorem passWB_two_pow {q a : ℕ} (ha : a < 2 ^ q) (b : ℕ) :
    passWB (((2 ^ a : ℕ)) : PassWord q) b = decide (b = a) := by
  rw [passWB_natCast (Nat.pow_lt_pow_right (by norm_num) ha), Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

/-- The pass word of one has only its lowest bit set. -/
theorem passWB_one (q b : ℕ) : passWB (1 : PassWord q) b = decide (b = 0) := by
  have h : (1 : PassWord q) = ((2 ^ 0 : ℕ) : PassWord q) := by rw [pow_zero, Nat.cast_one]
  rw [h]
  exact passWB_two_pow (Nat.two_pow_pos q) b

/-- All bits in the width of a pass word for negative one are set. -/
theorem passWB_neg_one {q b : ℕ} (hb : b < 2 ^ q) : passWB (-1 : PassWord q) b = true := by
  have hN : 1 ≤ 2 ^ (2 ^ q) := Nat.one_le_two_pow
  have h : (-1 : PassWord q) = ((2 ^ (2 ^ q) - 1 : ℕ) : PassWord q) := by
    rw [Nat.cast_sub hN, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [h, passWB_natCast (by omega), Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hb

/-- Subtracting a power of two from the modulus sets exactly the bits at or above its exponent. -/
theorem passWB_mask {q a b : ℕ} (ha : a ≤ 2 ^ q) (hb : b < 2 ^ q) :
    passWB (((2 ^ (2 ^ q) - 2 ^ a : ℕ)) : PassWord q) b = decide (a ≤ b) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 2 ^ a ≤ 2 ^ (2 ^ q) := Nat.pow_le_pow_right (by norm_num) ha
  rw [passWB_natCast (by omega)]
  have e : 2 ^ (2 ^ q) - 2 ^ a = (2 ^ (2 ^ q - a) - 1) * 2 ^ a := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel ha]
  rw [e, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hab : a ≤ b
  · have : b - a < 2 ^ q - a := by omega
    simp [hab, this]
  · simp [hab]

/-- Halving the unsigned word value reads the original bits shifted by one position. -/
theorem passWB_half {q : ℕ} (v : PassWord q) (b : ℕ) :
    passWB (((v.val / 2 : ℕ)) : PassWord q) b = passWB v (b + 1) := by
  have hv : v.val < 2 ^ (2 ^ q) := ZMod.val_lt v
  rw [passWB_natCast (lt_of_le_of_lt (Nat.div_le_self _ _) hv), Nat.testBit_div_two]
  rfl

/-- The first bit beyond the pass word width is clear. -/
theorem passWB_top {q : ℕ} (v : PassWord q) : passWB v (2 ^ q) = false :=
  Nat.testBit_lt_two_pow (ZMod.val_lt v)

/-! ## Division -/

/-- Dividing a packed address by the block width returns its block index. -/
theorem pdiv {a y M : ℕ} (hy : y < M) : (a * M + y) / M = a := by
  have hM : 0 < M := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hy, zero_add]

/-- Reducing a packed address modulo the block width returns its within-block offset. -/
theorem pmod {a y M : ℕ} (hy : y < M) : (a * M + y) % M = y := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

/-! ## Records -/

/-- The first word of the fraction record encodes the real numerator. -/
theorem passRB_real {q : ℕ} (z : GaussianFraction) {b : ℕ} (hb : b < 2 ^ q) :
    passRB q z b = passWB ((z.real : ℤ) : PassWord q) b := by
  unfold passRB
  rw [dite_eq_left (by omega)]
  have h := gaussianFractionRecordBits_at (q := q) z ⟨0, by norm_num⟩ ⟨b, hb⟩
  simp only [zero_mul, zero_add] at h
  exact h

/-- The second word of the fraction record encodes the imaginary numerator. -/
theorem passRB_imag {q : ℕ} (z : GaussianFraction) {b : ℕ} (hb : b < 2 ^ q) :
    passRB q z (2 ^ q + b) = passWB ((z.imag : ℤ) : PassWord q) b := by
  unfold passRB
  rw [dite_eq_left (by omega)]
  have h := gaussianFractionRecordBits_at (q := q) z ⟨1, by norm_num⟩ ⟨b, hb⟩
  simp only [one_mul] at h
  exact h

/-- The third word of the fraction record encodes the positive denominator. -/
theorem passRB_den {q : ℕ} (z : GaussianFraction) {b : ℕ} (hb : b < 2 ^ q) :
    passRB q z (2 * 2 ^ q + b) = passWB (((z.denominator : ℤ)) : PassWord q) b := by
  unfold passRB
  rw [dite_eq_left (by omega)]
  exact gaussianFractionRecordBits_at (q := q) z ⟨2, by norm_num⟩ ⟨b, hb⟩

/-- A record bit by row. -/
theorem passRB_eq {q : ℕ} (z : GaussianFraction) {j : ℕ} (hj : j < 3 * 2 ^ q) :
    passRB q z j = if j < 2 ^ q then passWB ((z.real : ℤ) : PassWord q) j
      else if j < 2 * 2 ^ q then passWB ((z.imag : ℤ) : PassWord q) (j - 2 ^ q)
      else passWB (((z.denominator : ℤ)) : PassWord q) (j - 2 * 2 ^ q) := by
  split_ifs with h1 h2
  · exact passRB_real z h1
  · have e : j = 2 ^ q + (j - 2 ^ q) := by omega
    rw [e, passRB_imag z (by omega)]
    congr 1
    omega
  · have e : j = 2 * 2 ^ q + (j - 2 * 2 ^ q) := by omega
    rw [e, passRB_den z (by omega)]
    congr 1
    omega

/-- At an in-range slot, the fraction read agrees with the packed record bit. -/
theorem passRB_record {q : ℕ} (z : GaussianFraction) {j : ℕ} (hj : j < 3 * 2 ^ q) :
    passRB q z j = gaussianFractionRecordBits (q := q) z ⟨j, hj⟩ := by
  unfold passRB
  rw [dite_eq_left hj]

/-! ## Stage induction -/

namespace PassData

variable (D : PassData)

/-- The first `E` registers of `s` are those of the register file. -/
def Holds (s : LayerSchedule) (E : ℕ) : Prop :=
  ∀ i < E, s.contents (fun j => D.ideal j.val) s.depth i = D.ideal i

/-- A read function agreeing with the register file below `E`. -/
def Reads (read : ℕ → Bool) (E : ℕ) : Prop := ∀ a < E, read a = D.ideal a

/-- Agreement on a register prefix restricts to any shorter prefix. -/
theorem Reads.mono {D : PassData} {read : ℕ → Bool} {E E' : ℕ} (h : D.Reads read E) (hE : E' ≤ E) :
    D.Reads read E' := fun a ha => h a (by omega)

/-- Correct routed outputs extend ideal register agreement while retaining the previous prefix. -/
theorem holds_regStage {s t : LayerSchedule} {E E' : ℕ} {route : ℕ → AddressedGate}
    {gather : ℕ → ℕ} (hs : D.Holds s E) (hE : E ≤ s.width) (hEE : E ≤ E')
    (hnew : ∀ read, D.Reads read E → ∀ x, x < E' - E → gather x < t.width ∧
      t.contents (fun j => (route j.val).eval read) t.depth (gather x) = D.ideal (E + x)) :
    D.Holds (regStage s E t route E' gather) E' := by
  intro i hi
  by_cases h : i < E
  · exact (regStage_old s t route gather _ hE h hi).trans (hs i h)
  · obtain ⟨hg, he⟩ := hnew _ (fun a ha => hs a ha) (i - E) (by omega)
    have e : E + (i - E) = i := by omega
    rw [e] at he
    exact (regStage_new s t route gather _ (by omega) hi hg).trans he

end PassData

/-! ## Banks -/

/-- A gathered output slot reads a register of the corresponding bank copy after its computation. -/
theorem bank_read (u : LayerSchedule) (n R : ℕ) (g : ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (inputs : ℕ → Fin u.literalCount → Bool)
    (hg : ∀ b < n, ∀ j : Fin u.literalCount, (g b j.val).eval read = inputs b j)
    (hR : R ≤ u.width) {x : ℕ} (hx : x < n * R) :
    bankGather u.width R x < (u.replicate n).width ∧
    (u.replicate n).contents (fun i => (bankRoute u g i.val).eval read) u.depth
      (bankGather u.width R x) = u.contents (inputs (x / R)) u.depth (x % R) := by
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; simp at hx
    · exact h
  have hb : x / R < n := (Nat.div_lt_iff_lt_mul hR0).mpr hx
  have hk : x % R < u.width := lt_of_lt_of_le (Nat.mod_lt _ hR0) hR
  refine ⟨bankGather_lt hx hR, ?_⟩
  exact bank_contents u n g read (fun b => inputs b.val) (fun b j => hg b.val b.isLt j)
    ⟨x / R, hb⟩ ⟨x % R, hk⟩

/-- A gathered slot of the subtraction bank reads a bit of the corresponding word difference. -/
theorem subBank_read {q n : ℕ} (g : ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (X Y : ℕ → PassWord q)
    (hg : ∀ b < n, ∀ j < 2 * 2 ^ q, (g b j).eval read =
      if j < 2 ^ q then passWB (X b) j else passWB (Y b) (j - 2 ^ q))
    {x : ℕ} (hx : x < n * 2 ^ q) :
    bankGather (passSub q).width (2 ^ q) x < ((passSub q).replicate n).width ∧
    ((passSub q).replicate n).contents (fun i => (bankRoute (passSub q) g i.val).eval read)
      (passSub q).depth (bankGather (passSub q).width (2 ^ q) x) =
      passWB (X (x / 2 ^ q) - Y (x / 2 ^ q)) (x % 2 ^ q) := by
  have hg' : ∀ b < n, ∀ j : Fin (passSub q).literalCount, (g b j.val).eval read =
      carryInputs (modularBit (X b)) (modularBit (Y b)) j := by
    intro b hb j
    rw [hg b hb j.val j.isLt]
    unfold carryInputs
    split_ifs <;> rfl
  obtain ⟨h1, h2⟩ := bank_read (passSub q) n (2 ^ q) g read
    (fun b => carryInputs (modularBit (X b)) (modularBit (Y b))) hg' (passSub q).resultCount_le hx
  refine ⟨h1, h2.trans ?_⟩
  have hk : x % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos q)
  exact (LayerSchedule.eval_eq_contents (passSub q) _ ⟨x % 2 ^ q, hk⟩).symm.trans
    (wordSubtractSchedule_eval (X (x / 2 ^ q)) (Y (x / 2 ^ q)) ⟨x % 2 ^ q, hk⟩)

end RelativizedClasses
