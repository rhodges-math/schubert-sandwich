import SchubertSandwich.LinearProgramming.Words.Mul

/-!
# Division and quotients of fixed-width words

Unsigned long division computes quotient and remainder with fixed-width words. Signed division
of absolute values yields truncated and exact integer quotients in polynomial time.
-/

namespace LinearProgramming

open Complexity

/-- A one-bit head selector chooses exactly the indicated branch string. -/
theorem selectHead_single (b : Bool) (x y : List Bool) :
    Cobham.selectHead [b] x y = if b = true then x else y := by
  cases b <;> rfl

/-- The fixed-width binary encoding of zero consists entirely of false bits. -/
theorem toBitsLE_zero (W : ℕ) : Nat.toBitsLE W 0 = List.replicate W false :=
  ((eq_toBitsLE_iff (by positivity)).mpr ⟨by simp, binValLE_replicate_false W⟩).symm

/-- Appending a false most-significant digit preserves the unsigned value. -/
theorem binValLE_append_false : ∀ x : List Bool, binValLE (x ++ [false]) = binValLE x
  | [] => rfl
  | b :: x => by rw [List.cons_append, binValLE_cons, binValLE_cons, binValLE_append_false x]

/-- The comparison flag of two binary expansions of the same length. -/
theorem ltFlag_toBitsLE {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    ltFlag (Nat.toBitsLE W a) (Nat.toBitsLE W b) = [decide (a < b)] := by
  have h := ltFlag_eq_true_iff (Nat.toBitsLE W a) (Nat.toBitsLE W b) (by simp)
  rw [binValLE_toBitsLE, binValLE_toBitsLE, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  rw [ltFlag_eq _ _ (by simp)] at h ⊢
  by_cases hab : a < b
  · simp only [hab, decide_true]
    exact h.mpr hab
  · simp only [hab, decide_false, List.cons.injEq, and_true]
    by_contra hne
    simp only [Bool.not_eq_false] at hne
    exact hab (h.mp (by rw [hne]))

/-! ### Unsigned long division -/

/-- One step of long division by `y`. The state is a pair: the quotient so far, of the width of
`y`, and the remainder, one digit wider. The digit `b` is brought down into the remainder, and `y`
is subtracted if it fits; the quotient digit records whether it did. -/
def divStep (y : List Bool) (b : Bool) (s : List Bool) : List Bool :=
  Cobham.selectHead (ltFlag ((b :: pairSnd s).take (y.length + 1)) (y ++ [false]))
    (pair ((false :: pairFst s).take y.length) ((b :: pairSnd s).take (y.length + 1)))
    (pair ((true :: pairFst s).take y.length)
      (wsub ((b :: pairSnd s).take (y.length + 1)) (y ++ [false])))

/-- Long division of the dividend `t` by `y`, over the digits of `t` from the most significant one
down. -/
def divAux (y : List Bool) : List Bool → List Bool
  | [] => pair (List.replicate y.length false) (List.replicate (y.length + 1) false)
  | b :: t => divStep y b (divAux y t)

/-- The quotient of unsigned words. -/
def udiv (x y : List Bool) : List Bool := pairFst (divAux y x)


/-- Every unsigned division accumulator is a pair with the declared quotient and remainder
lengths. -/
theorem divAux_eq_pair (y : List Bool) :
    ∀ t, ∃ q r, divAux y t = pair q r ∧ q.length = y.length ∧ r.length = y.length + 1
  | [] => ⟨_, _, rfl, by simp, by simp⟩
  | b :: t => by
    obtain ⟨q, r, h, hq, hr⟩ := divAux_eq_pair y t
    have hlen : ((b :: r).take (y.length + 1)).length = (y ++ [false]).length := by simp [hr]
    rw [divAux, h, divStep, pairFst_pair, pairSnd_pair, ltFlag_eq _ _ hlen.symm,
      selectHead_single]
    split
    · exact ⟨_, _, rfl, by simp [hq], by simp [hr]⟩
    · refine ⟨_, _, rfl, by simp [hq], ?_⟩
      rw [wsub, length_wadd _ _ (by rw [length_wneg, hlen])]
      simp [hr]

/-- The unsigned division accumulator has a fixed length determined by the divisor width. -/
theorem length_divAux (y t : List Bool) : (divAux y t).length = 3 * y.length + 3 := by
  obtain ⟨q, r, h, hq, hr⟩ := divAux_eq_pair y t
  rw [h, pair_length, hq, hr]
  omega

/-- **Long division computes the quotient and the remainder** of every dividend with at most as
many digits as the divisor. -/
theorem divAux_eq (y : List Bool) (hy : 0 < binValLE y) :
    ∀ t : List Bool, t.length ≤ y.length →
      divAux y t = pair (Nat.toBitsLE y.length (binValLE t / binValLE y))
        (Nat.toBitsLE (y.length + 1) (binValLE t % binValLE y))
  | [], _ => by simp [divAux, binValLE, toBitsLE_zero]
  | b :: t, ht => by
    have htW : t.length + 1 ≤ y.length := by simpa using ht
    rw [divAux, divAux_eq y hy t (by omega), divStep, pairFst_pair, pairSnd_pair, binValLE_cons]
    set W := y.length with hW
    set d := binValLE y with hd
    set v := binValLE t with hv
    have hdW : d < 2 ^ W := binValLE_lt y
    have hvt : v < 2 ^ t.length := binValLE_lt t
    have hv2 : 2 * v < 2 ^ W := by
      calc 2 * v < 2 * 2 ^ t.length := by omega
        _ = 2 ^ (t.length + 1) := by ring
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) htW
    have hmod : v % d < d := Nat.mod_lt _ hy
    have hdiv : v / d ≤ v := Nat.div_le_self v d
    have hb : b.toNat < 2 := by cases b <;> simp
    have hW1 : (2 : ℕ) ^ (W + 1) = 2 * 2 ^ W := by ring
    have hr : (b :: Nat.toBitsLE (W + 1) (v % d)).take (W + 1) =
        Nat.toBitsLE (W + 1) (b.toNat + 2 * (v % d)) := by
      have h1 : v % d < 2 ^ (W + 1) := by omega
      have h2 : b.toNat + 2 * (v % d) < 2 ^ (W + 1) := by omega
      rw [eq_toBitsLE_iff h2]
      refine ⟨by simp, ?_⟩
      rw [binValLE_take, binValLE_cons, binValLE_toBitsLE, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2]
    have hy' : y ++ [false] = Nat.toBitsLE (W + 1) d := by
      rw [eq_toBitsLE_iff (by omega)]
      exact ⟨by simp [hW], binValLE_append_false y⟩
    have hq : ∀ c : Bool, (c :: Nat.toBitsLE W (v / d)).take W =
        Nat.toBitsLE W (c.toNat + 2 * (v / d)) := by
      intro c
      have hc : c.toNat < 2 := by cases c <;> simp
      have hlt : c.toNat + 2 * (v / d) < 2 ^ W := by
        have : 2 * (v / d) + 2 ≤ 2 ^ W := by
          have h2 : 2 ^ (t.length + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) htW
          rw [pow_succ] at h2
          omega
        omega
      have h3 : v / d < 2 ^ W := by omega
      rw [eq_toBitsLE_iff hlt]
      refine ⟨by simp, ?_⟩
      rw [binValLE_take, binValLE_cons, binValLE_toBitsLE, Nat.mod_eq_of_lt h3,
        Nat.mod_eq_of_lt hlt]
    rw [hr, hy', ltFlag_toBitsLE (by omega) (by omega), selectHead_single]
    by_cases hc : b.toNat + 2 * (v % d) < d
    · rw [ite_eq_left (by simpa using hc), hq false]
      obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hy).mpr
        (show b.toNat + 2 * (v % d) + d * (2 * (v / d)) = b.toNat + 2 * v ∧
          b.toNat + 2 * (v % d) < d from ⟨by
            have := Nat.div_add_mod v d
            nlinarith, hc⟩)
      rw [h1, h2]
      simp
    · rw [ite_eq_right (by simpa using hc), hq true]
      have hsub : wsub (Nat.toBitsLE (W + 1) (b.toNat + 2 * (v % d))) (Nat.toBitsLE (W + 1) d)
          = Nat.toBitsLE (W + 1) (b.toNat + 2 * (v % d) - d) := by
        rw [← word_natCast, ← word_natCast, wsub_word, ← word_natCast]
        congr 1
        push_cast [show d ≤ b.toNat + 2 * (v % d) by omega]
        ring
      rw [hsub]
      obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hy).mpr
        (show b.toNat + 2 * (v % d) - d + d * (1 + 2 * (v / d)) = b.toNat + 2 * v ∧
          b.toNat + 2 * (v % d) - d < d from ⟨by
            have := Nat.div_add_mod v d
            have hle : d ≤ b.toNat + 2 * (v % d) := by omega
            zify [hle]
            have hc' : (d : ℤ) * (v / d : ℕ) + (v % d : ℕ) = v := by exact_mod_cast this
            nlinarith, by omega⟩)
      rw [h1, h2]
      simp [Bool.toNat_true]

/-- **Quotient of unsigned words.** -/
theorem udiv_toBitsLE {W a d : ℕ} (ha : a < 2 ^ W) (hd : 0 < d) (hdW : d < 2 ^ W) :
    udiv (Nat.toBitsLE W a) (Nat.toBitsLE W d) = Nat.toBitsLE W (a / d) := by
  have hy : binValLE (Nat.toBitsLE W d) = d := by
    rw [binValLE_toBitsLE, Nat.mod_eq_of_lt hdW]
  have hx : binValLE (Nat.toBitsLE W a) = a := by
    rw [binValLE_toBitsLE, Nat.mod_eq_of_lt ha]
  rw [udiv, divAux_eq _ (by rw [hy]; exact hd) _ (by simp), pairFst_pair, hx, hy,
    Nat.length_toBitsLE]


/-- One unsigned division step on polynomial-time strings is polynomial-time. -/
theorem divStep_mem_FP {Y S : List Bool → List Bool} (hY : Y ∈ FP) (hS : S ∈ FP) (b : Bool) :
    (fun z => divStep (Y z) b (S z)) ∈ FP := by
  have hW1 : UnaryFn fun z => (Y z).length + 1 := (UnaryFn.length hY).add (UnaryFn.const 1)
  have hr : (fun z => (b :: pairSnd (S z)).take ((Y z).length + 1)) ∈ FP :=
    take_mem_FP (mem_FP_comp (mem_FP_comp hS pairSnd_mem_FP) (Cobham.cons_mem_FP b)) hW1
  have hy : (fun z => Y z ++ [false]) ∈ FP := Cobham.appendFn_mem_FP hY (constFn_mem_FP _)
  have hq : ∀ c : Bool, (fun z => (c :: pairFst (S z)).take (Y z).length) ∈ FP := fun c =>
    take_mem_FP (mem_FP_comp (mem_FP_comp hS pairFst_mem_FP) (Cobham.cons_mem_FP c))
      (UnaryFn.length hY)
  exact Cobham.selectHeadFn_mem_FP (ltFlagFn_mem_FP hr hy) (mem_FP_pair (hq false) hr)
    (mem_FP_pair (hq true) (wsub_mem_FP hr hy))

/-- The complete unsigned division accumulation on polynomial-time strings is polynomial-time. -/
theorem divAux_mem_FP {X Y : List Bool → List Bool} (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => divAux (Y z) (X z)) ∈ FP := by
  have hw : (fun q => pairFst (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hs : (fun q => pairSnd (pairFst q)) ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hE : (fun z => pair (List.replicate (Y z).length false)
      (List.replicate ((Y z).length + 1) false)) ∈ FP :=
    mem_FP_pair ((UnaryFn.length hY).replicate_mem_FP false)
      (((UnaryFn.length hY).add (UnaryFn.const 1)).replicate_mem_FP false)
  obtain ⟨p, hp⟩ := Cobham.output_length_poly_of_mem_FP hY
  exact recFold_mem_FP_of_bound (g := fun z t => divAux (Y z) t)
    (divStep_mem_FP hw hs false) (divStep_mem_FP hw hs true) hE hY hX (fun _ => rfl)
    (fun _ _ => by simp [divAux]) (fun _ _ => by simp [divAux])
    ((PolyBound.const 3).mul (PolyBound.eval p) |>.add (PolyBound.const 3)) fun z t _ => by
      rw [length_divAux]
      have := hp z
      omega

/-- The total unsigned quotient-word program is polynomial-time. -/
theorem udiv_mem_FP {X Y : List Bool → List Bool} (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => udiv (X z) (Y z)) ∈ FP :=
  mem_FP_comp (divAux_mem_FP hX hY) pairFst_mem_FP


/-! ### Signed division -/

/-- The absolute value of a word. -/
def wabs (x : List Bool) : List Bool := Cobham.selectHead [msb x] (wneg x) x

/-- For a fitting signed integer, the absolute-value word encodes its natural magnitude. -/
theorem wabs_word {W : ℕ} {a : ℤ} (h : Fits W a) : wabs (word W a) = Nat.toBitsLE W a.natAbs := by
  rw [wabs, msb_word h, selectHead_single, ← word_natCast]
  by_cases ha : a < 0
  · rw [ite_eq_left (by simpa using ha), wneg_word]
    congr 1
    omega
  · rw [ite_eq_right (by simpa using ha)]
    congr 1
    omega

/-- Computing the absolute-value word of a polynomial-time string is polynomial-time. -/
theorem wabs_mem_FP {X : List Bool → List Bool} (hX : X ∈ FP) : (fun z => wabs (X z)) ∈ FP :=
  Cobham.selectHeadFn_mem_FP (msb_mem_FP hX) (wneg_mem_FP hX) hX

/-- Truncated division of words: the quotient of the absolute values, with the sign of the
product. -/
def wtdiv (x y : List Bool) : List Bool :=
  Cobham.selectHead [msb x == msb y] (udiv (wabs x) (wabs y)) (wneg (udiv (wabs x) (wabs y)))

/-- **Truncated division of words** of integers that fit. -/
theorem wtdiv_word {W : ℕ} {a b : ℤ} (ha : Fits W a) (hb : Fits W b) (hb0 : b ≠ 0) :
    wtdiv (word W a) (word W b) = word W (a.tdiv b) := by
  have hpow : (2 : ℤ) ^ (W - 1) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : ∀ c : ℤ, Fits W c → c.natAbs < 2 ^ W := fun c hc => by
    have h1 : ((c.natAbs : ℕ) : ℤ) < 2 ^ W := by
      rw [Int.natCast_natAbs]
      exact lt_of_lt_of_le hc hpow
    exact_mod_cast h1
  have hq : udiv (wabs (word W a)) (wabs (word W b)) = word W (a.natAbs / b.natAbs : ℕ) := by
    rw [wabs_word ha, wabs_word hb, udiv_toBitsLE (hlt a ha) (Int.natAbs_pos.mpr hb0) (hlt b hb),
      word_natCast]
  rw [wtdiv, hq, msb_word ha, msb_word hb, selectHead_single, wneg_word]
  have key : a.tdiv b = (if a < 0 ↔ b < 0 then 1 else -1) * ((a.natAbs / b.natAbs : ℕ) : ℤ) := by
    rw [Int.ofNat_tdiv]
    rcases Int.natAbs_eq a with h1 | h1 <;> rcases Int.natAbs_eq b with h2 | h2
    · rw [ite_eq_left (by omega)]
      conv_lhs => rw [h1, h2]
      ring
    · rw [ite_eq_right (by omega)]
      conv_lhs => rw [h1, h2, Int.tdiv_neg]
      ring
    · by_cases ha0 : a = 0
      · subst ha0
        simp
      rw [ite_eq_right (by omega)]
      conv_lhs => rw [h1, h2, Int.neg_tdiv]
      ring
    · by_cases ha0 : a = 0
      · subst ha0
        simp
      rw [ite_eq_left (by omega)]
      conv_lhs => rw [h1, h2, Int.neg_tdiv, Int.tdiv_neg, neg_neg]
      ring
  rw [key]
  by_cases hs : (a < 0 ↔ b < 0)
  · rw [ite_eq_left (by simpa [beq_iff_eq] using hs), ite_eq_left hs, one_mul]
  · rw [ite_eq_right (by simpa [beq_iff_eq] using hs), ite_eq_right hs, neg_one_mul]

/-- **Exact division of words.** -/
theorem wtdiv_word_of_dvd {W : ℕ} {a b : ℤ} (ha : Fits W a) (hb : Fits W b) (hb0 : b ≠ 0)
    (hdvd : b ∣ a) : wtdiv (word W a) (word W b) = word W (a / b) := by
  rw [wtdiv_word ha hb hb0, Int.tdiv_eq_ediv_of_dvd hdvd]

/-- The total signed truncated-division program is polynomial-time. -/
theorem wtdiv_mem_FP {X Y : List Bool → List Bool} (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => wtdiv (X z) (Y z)) ∈ FP := by
  have hflag : (fun z => [msb (X z) == msb (Y z)]) ∈ FP := by
    refine mem_FP_of_eq (Cobham.selectHeadFn_mem_FP (msb_mem_FP hX) (msb_mem_FP hY)
      (notBitFn_mem_FP (msb_mem_FP hY))) fun z => ?_
    rw [selectHead_single]
    cases msb (X z) <;> cases msb (Y z) <;> rfl
  have hq := udiv_mem_FP (wabs_mem_FP hX) (wabs_mem_FP hY)
  exact Cobham.selectHeadFn_mem_FP hflag hq (wneg_mem_FP hq)

variable {W : List Bool → ℕ} {v w : List Bool → ℤ}

/-- Fitting integer word families admit polynomial-time truncated division by a nonzero divisor. -/
theorem WordFn.tdiv (hv : WordFn W v) (hw : WordFn W w) (hvf : ∀ z, Fits (W z) (v z))
    (hwf : ∀ z, Fits (W z) (w z)) (hw0 : ∀ z, w z ≠ 0) : WordFn W fun z => (v z).tdiv (w z) :=
  mem_FP_of_eq (wtdiv_mem_FP hv hw) fun z => wtdiv_word (hvf z) (hwf z) (hw0 z)

/-- Signed truncated division is polynomial-time also when the denominator can be zero. -/
theorem WordFn.tdiv_total (hv : WordFn W v) (hw : WordFn W w)
    (hvf : ∀ z, Fits (W z) (v z)) (hwf : ∀ z, Fits (W z) (w z))
    (hwidth : ∀ z, 2 ≤ W z) : WordFn W fun z => (v z).tdiv (w z) := by
  have hW := hv.width
  have hz : FPPred (fun z => w z = 0) :=
    FPPred.eq_of_wordFn hw (WordFn.const hW 0) fun z => by
      simpa only [sub_zero] using hwf z
  have hone (z : List Bool) : Fits (W z) 1 := by
    have hp : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (W z - 1) :=
      pow_le_pow_right₀ (by norm_num) (by have h := hwidth z; omega)
    change |(1 : ℤ)| < (2 : ℤ) ^ (W z - 1)
    norm_num only [pow_one, abs_one] at hp ⊢
    omega
  have hs := WordFn.ite hz (WordFn.const hW 1) hw
  have hsf : ∀ z, Fits (W z) (if w z = 0 then 1 else w z) := by
    intro z
    split_ifs
    · exact hone z
    · exact hwf z
  have hs0 : ∀ z, (if w z = 0 then 1 else w z) ≠ 0 := by
    intro z
    split_ifs with h
    · norm_num
    · exact h
  exact (WordFn.ite hz (WordFn.const hW 0) (hv.tdiv hs hvf hsf hs0)).of_eq fun z => by
    by_cases h : w z = 0 <;> simp [h]

/-- Exact division of fitting integer word families by a nonzero divisor is polynomial-time. -/
theorem WordFn.div_of_dvd (hv : WordFn W v) (hw : WordFn W w) (hvf : ∀ z, Fits (W z) (v z))
    (hwf : ∀ z, Fits (W z) (w z)) (hw0 : ∀ z, w z ≠ 0) (hdvd : ∀ z, w z ∣ v z) :
    WordFn W fun z => v z / w z :=
  (hv.tdiv hw hvf hwf hw0).of_eq fun z => Int.tdiv_eq_ediv_of_dvd (hdvd z)

end LinearProgramming
