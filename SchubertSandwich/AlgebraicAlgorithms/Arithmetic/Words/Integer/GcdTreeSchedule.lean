import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdBankInvariant

/-! # Exact modular execution of the balanced integer common-factor tree -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Every leaf occupies the leading coefficient slot of one constant-width block. -/
noncomputable def integerGcdTreeInputs {q t size : ℕ} (values : ℕ → ℤ[X]) :
    Fin (2 ^ t * (integerGcdSchedule q size).width) → Bool :=
  encodedProductInputs (integerGcdSchedule q size) rfl
    (fun p => polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) values 0

/-- Each round replaces two adjacent polynomial records by the unreduced common factor. -/
abbrev integerGcdTreeSchedule (q size t : ℕ) : LayerSchedule :=
  encodedProductBank (2 ^ q * 2 ^ q) t (integerGcdSchedule q size) rfl

private theorem gcdTreeRegisterBits_monotone (size width : ℕ) :
    Monotone (gcdTreeRegisterBits size width) := by
  intro a b hab
  have hbase : 0 < 2 * (size + 1) := by positivity
  unfold gcdTreeRegisterBits
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hbase hab)

private theorem integerGcdTreeSchedule_round {q size t degree bits : ℕ}
    (hq : 0 < q) (hsize : size + 1 ≤ 2 ^ q) (hs : degree + degree ≤ size)
    (hw : gcdTreeRegisterBits size bits t + 1 < 2 ^ q)
    (values : ℕ → ℤ[X]) (hn : ∀ j, values j ≠ 0)
    (hd : ∀ j, (values j).natDegree ≤ degree) (hb : ∀ j k, |(values j).coeff k| ≤ (2 : ℤ) ^ bits)
    (r : ℕ) (hr : r ≤ t) (b : Fin (2 ^ t)) (i : Fin (2 ^ q * 2 ^ q)) :
    let f := integerGcdBankValue size (fun j : Fin (2 ^ t) => values j.val)
    let S := integerGcdTreeSchedule q size t
    let P := integerGcdSchedule q size
    S.contents (integerGcdTreeInputs values) (r * (P.depth + 1)) (b.val * P.width + i.val) =
      polynomialPrefixBits ((f r b).map (Int.castRingHom (Word q))) i := by
  intro f S P
  let n := 2 ^ q
  let seed := bitSource (2 ^ t * P.width)
  let encode := fun p : ℤ[X] => polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  let code := integerGcdTreeInputs (q := q) (t := t) (size := size) values
  have hnpos : 0 < n * n := Nat.mul_pos (Nat.two_pow_pos q) (Nat.two_pow_pos q)
  have leout : n * n ≤ P.width := P.resultCount_le
  induction r generalizing b i with
  | zero =>
    let h : Fin (2 ^ t) → Fin P.literalCount → Bool :=
      fun b => binaryBitInputs (s := P) rfl (encode (values b.val)) (encode 0)
    let j : Fin P.width := i.castLE leout
    rw [zero_mul]
    change (P.replicate (2 ^ t)).contents (P.packBlocks h) 0 (b.val * P.width + j.val) = _
    rw [P.replicate_contents h 0 b j]
    have hi : i.val < P.literalCount := i.isLt.trans_le (by change n*n ≤ 2*(n*n); omega)
    change P.contents (h b) 0 i.val = encode (values b.val) i
    simp only [LayerSchedule.contents, dite_eq_left hi, h, binaryBitInputs, carryInputs,
      Fin.val_cast,
      dite_eq_left i.isLt]
  | succ r ih =>
    let v := f r
    let l := productLeftBlock b
    let u := productRightBlock b
    have hlev : r < t := Nat.lt_of_succ_le hr
    have hfit := (gcdTreeRegisterBits_monotone size bits hlev.le)
    have hbits : gcdTreeRegisterBits size bits r + 1 < n := (Nat.add_le_add_right hfit
      1).trans_lt hw
    have hrem : remainderDeterminantBits size (gcdTreeRegisterBits size bits r) + 1 < n := by
      have hh := remainderBits_le_nextGcdTreeBits size bits r
      have hsmall : remainderDeterminantBits size (gcdTreeRegisterBits size bits r) ≤
          remainderNumeratorBits size (gcdTreeRegisterBits size bits r) := by
        unfold remainderNumeratorBits
        omega
      exact (Nat.add_le_add_right (hsmall.trans (hh.trans
        (gcdTreeRegisterBits_monotone size bits hr))) 1).trans_lt hw
    have hdomain (j : Fin (2 ^ t)) :=
      integerGcdBankValue_bounds (fun z => values z.val) hs (fun a => hn a.val)
        (fun a => hd a.val) (fun a => hb a.val) r j
    have hexec (i : Fin (n*n)) : P.circuit.eval (binaryBitInputs (s := P) rfl (encode (v l))
      (encode (v u))) i =
        encode (integerGcdPair (v l) (v u) size) i := by
      obtain ⟨k, bit, h⟩ := exists_block_address i
      have e : i = polynomialPrefixAddress k bit := Fin.ext h
      subst i
      rw [show binaryBitInputs (s := P) rfl (encode (v l)) (encode (v u)) = remainderPairBits
        (v l) (v u) from rfl,
        integerGcdSchedule_eval hq hsize hrem hbits (hdomain l).1 (hdomain u).1
          ((Nat.add_le_add (hdomain l).2.1 (hdomain u).2.1).trans hs) (hdomain l).2.2
            (hdomain u).2.2]
      change _ = polynomialPrefixBits ((integerGcdPair (v l) (v u) size).map (Int.castRingHom
        (Word q)))
        (polynomialPrefixAddress k bit)
      rw [polynomialPrefixBits_at, coeff_map]
      rfl
    have hround := balancedBitTail_round_at hlev hnpos P seed rfl rfl rfl code encode
      (fun p q => integerGcdPair p q size) v
      (fun b i => by
        change S.contents code (0 + r * (P.depth + 1)) (b.val * P.width + i.val) = _
        rw [Nat.zero_add]
        exact ih (Nat.le_of_succ_le hr) b i) b hexec i
    rw [show seed.depth = 0 from rfl, Nat.zero_add] at hround
    change S.contents code ((r + 1) * (P.depth + 1)) (b.val * P.width + i.val) =
      encode (integerGcdPair (v l) (v u) size) i at hround
    change S.contents code ((r + 1) * (P.depth + 1)) (b.val * P.width + i.val) =
      encode (f (r + 1) b) i
    have ef : f (r + 1) b = integerGcdPair (v l) (v u) size := by
      change integerGcdBankValue size (fun j : Fin (2 ^ t) => values j.val) (r + 1) b = _
      rw [integerGcdBankValue]
    rw [ef]
    exact hround

/-- The terminal coefficient word is the corresponding word of the balanced determinant result. -/
theorem integerGcdTreeSchedule_eval {q size t degree bits : ℕ}
    (hq : 0 < q) (hsize : size + 1 ≤ 2 ^ q) (hs : degree + degree ≤ size)
    (hw : gcdTreeRegisterBits size bits t + 1 < 2 ^ q)
    (values : ℕ → ℤ[X]) (hn : ∀ j, values j ≠ 0)
    (hd : ∀ j, (values j).natDegree ≤ degree) (hb : ∀ j k, |(values j).coeff k| ≤ (2 : ℤ) ^ bits)
    (i : Fin (2 ^ q * 2 ^ q)) :
    let S := integerGcdTreeSchedule q size t
    S.circuit.eval (integerGcdTreeInputs values) i =
      polynomialPrefixBits ((integerGcdTree size values t 0).map (Int.castRingHom (Word q))) i := by
  intro S
  have h := integerGcdTreeSchedule_round hq hsize hs hw values hn hd hb t le_rfl
    (0 : Fin (2 ^ t)) i
  dsimp only at h
  rw [integerGcdBankValue_eq_tree values t (0 : Fin (2 ^ t)) (by simp)] at h
  have depth : S.depth = 0 + t * ((integerGcdSchedule q size).depth + 1) := rfl
  rw [S.eval_eq_contents, depth, Nat.zero_add]
  simpa only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] using h

/-- The descriptor follows the common-factor bank's fixed period and sibling offsets. -/
theorem integerGcdTreeDirectory {q size r : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (ht : UnaryFn r) :
    LayerDirectory (fun x => integerGcdTreeSchedule (q x) (size x) (r x)) :=
  let n := DirectoryNat.twoPow hq
  (integerGcdDirectory hq hs).encodedProductBank (n.mul n) ht (fun _ => rfl)

end RelativizedClasses
