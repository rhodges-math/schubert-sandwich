import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.AvoidG
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Var
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivativeBounds

/-! # Tests selection, line gadgets: the segment test

From the gcd plane `G` (`avoidGcdSchedule`), the schedule computes `G(0) ≠ 0`, `G(1) ≠ 0` and the
sign of `var(G, G')(1) - var(G, G')(0)` (core on `(G, G')`, one word subtraction, the sign bit);
`rationalLineAvoidsRoots_integer` turns these into the segment test. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The prefix bits of an integer polynomial. -/
noncomputable abbrev planeBits (q : ℕ) (G : ℤ[X]) : Fin (2 ^ q * 2 ^ q) → Bool :=
  polynomialPrefixBits (G.map (Int.castRingHom (Word q)))

/-- A packed plane address reads the bit of the indicated polynomial coefficient. -/
theorem planeBits_block {q : ℕ} (G : ℤ[X]) {b i : ℕ} (hb : b < 2 ^ q) (hi : i < 2 ^ q)
    (h : b * 2 ^ q + i < 2 ^ q * 2 ^ q) :
    planeBits q G ⟨b * 2 ^ q + i, h⟩ = modularBit ((G.coeff b : ℤ) : Word q) ⟨i, hi⟩ := by
  have e := polynomialPrefixBits_at (G.map (Int.castRingHom (Word q))) ⟨b, hb⟩ ⟨i, hi⟩
  rw [coeff_map] at e
  exact e

/-- Quotient and remainder split a plane address into coefficient index and bit offset. -/
theorem prefixAddress_decomp {q w : ℕ} (hw : w < 2 ^ q * 2 ^ q) :
    polynomialPrefixAddress (q := q) ⟨w / 2 ^ q, Nat.div_lt_of_lt_mul hw⟩
      ⟨w % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩ = ⟨w, hw⟩ := by
  apply Fin.ext
  simp only [polynomialPrefixAddress]
  exact Nat.div_add_mod' w (2 ^ q)

/-! ## The schedule -/

/-- `(G, G')` from the plane of `G`. -/
abbrev avoidPairSchedule (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q * 2 ^ q)).parallelPair (parallelDerivativeSchedule q 1)

/-- The variation words of `(G, G')` at `0` and `1`. -/
abbrev avoidCore (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  (avoidPairSchedule q).routeInto (core q degree) AddressedGate.copy

/-- Word `1` minus word `0`. -/
def avoidCmpRoute (q i : ℕ) : AddressedGate :=
  if i < 2 ^ q then .copy (2 ^ q + i) else .copy (i - 2 ^ q)

/-- Subtract the endpoint variation words to compare their sign-variation counts. -/
abbrev avoidCmp (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  (avoidCore core q degree).routeInto (wordSubtractSchedule q) (avoidCmpRoute q)

/-- `G(0) ≠ 0`. -/
abbrev avoidZ0 (q : ℕ) : LayerSchedule := orWord (bitSource (2 ^ q * 2 ^ q)) 0 q

/-- `G(1) ≠ 0`. -/
abbrev avoidZ1 (q : ℕ) : LayerSchedule :=
  orWord ((bitSource (2 ^ q * 2 ^ q)).routeInto (wordSumSchedule q)
    (selWordSumRoute q (fun b i => .copy (b * 2 ^ q + i)))) 0 q

/-- The segment-test bank runs the variation comparison alongside both endpoint zero tests. -/
abbrev avoidBank (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  (avoidCmp core q degree).parallelPair ((avoidZ0 q).parallelPair (avoidZ1 q))

/-- The first gates combine the nonzero endpoint flags and negate the strict variation-drop flag. -/
def avoidGate1 (q RC w : ℕ) : AddressedGate :=
  if w = 0 then .conj (RC + 0) (RC + 1) else .neg (2 ^ q - 1)

/-- The segment test on a loaded pair `(U, V)`. -/
abbrev avoidTest (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  gateLayer (gateLayer ((avoidGcdSchedule q (2 * degree)).routeInto (avoidBank core q degree)
    AddressedGate.copy) 2 (avoidGate1 q (avoidCmp core q degree).resultCount)) 1 (fun _ =>
      .conj 0 1)

/-- The segment test of a node record on `[a, b]`. -/
abbrev lineAvoidSchedule (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  (lineRecordSchedule q degree).routeInto (avoidTest core q degree) AddressedGate.copy

/-! ## The pair `(G, G')` -/

/-- The pair circuit writes the polynomial and its derivative as consecutive coefficient planes. -/
theorem avoidPair_contents {q : ℕ} {G : ℤ[X]} (hG : G.natDegree < 2 ^ q) (hq : 1 < 2 ^ q)
    {j : ℕ} (hj : j < 2 * (2 ^ q * 2 ^ q)) :
    (avoidPairSchedule q).contents (planeBits q G) (avoidPairSchedule q).depth j =
      remainderPairBits (q := q) G (derivative G) ⟨j, hj⟩ := by
  unfold remainderPairBits carryInputs
  by_cases hjN : j < 2 ^ q * 2 ^ q
  · rw [dite_eq_left hjN, LayerSchedule.parallelPair_left_contents (bitSource (2 ^ q * 2 ^ q))
      (parallelDerivativeSchedule q 1) rfl _ hjN]
    exact bitSource_contents _ ⟨j, hjN⟩
  · rw [dite_eq_right hjN]
    have hw : j - 2 ^ q * 2 ^ q < 2 ^ q * 2 ^ q := by omega
    have h2 : (avoidPairSchedule q).contents (planeBits q G) (avoidPairSchedule q).depth
        (2 ^ q * 2 ^ q + (j - 2 ^ q * 2 ^ q)) =
        (parallelDerivativeSchedule q 1).contents (planeBits q G) (parallelDerivativeSchedule
          q 1).depth
          (j - 2 ^ q * 2 ^ q) :=
      LayerSchedule.parallelPair_right_contents (bitSource (2 ^ q * 2 ^ q))
        (parallelDerivativeSchedule q 1) rfl _ hw
    rw [Nat.add_sub_cancel' (by omega)] at h2
    rw [h2]
    have hd := parallelIntegerDerivativeSchedule_eval G hG hq
      ⟨(j - 2 ^ q * 2 ^ q) / 2 ^ q, Nat.div_lt_of_lt_mul hw⟩
      ⟨(j - 2 ^ q * 2 ^ q) % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
    rw [prefixAddress_decomp hw, LayerSchedule.eval_eq_contents] at hd
    refine hd.trans ?_
    rw [Function.iterate_one]
    unfold polynomialPrefixBits
    rw [coeff_map]
    rfl

/-! ## The variation words and their comparison -/

section Core

variable {core : ℕ → ℕ → LayerSchedule} {budget : ℕ → ℕ → ℕ}

/-- The Sturm core returns the endpoint variation word for the polynomial and its derivative. -/
theorem avoidCore_word (hcore : IntegerSturmUnitSchedule core budget) {q degree bits : ℕ}
    {G : ℤ[X]} (hGd : G.natDegree ≤ degree) (hsize : degree + 1 ≤ 2 ^ q) (hq : 1 < 2 ^ q)
    (hG : ∀ j, |G.coeff j| ≤ (2 : ℤ) ^ bits) (hG' : ∀ j, |(derivative G).coeff j| ≤ (2 : ℤ) ^ bits)
    (hbud : budget degree bits < 2 ^ q) (t : Fin 2) (bit : Fin (2 ^ q)) :
    (avoidCore core q degree).contents (planeBits q G) (avoidCore core q degree).depth
        (t.val * 2 ^ q + bit.val) =
      modularBit ((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
        ((G.map (Int.castRingHom ℚ)).derivative) (t.val : ℚ)) : ℕ) : Word q) bit := by
  have hnext : (fun i : Fin (core q degree).literalCount => (AddressedGate.copy i.val).eval
      ((avoidPairSchedule q).contents (planeBits q G) (avoidPairSchedule q).depth)) =
      fun i => remainderPairBits (q := q) G (derivative G) (Fin.cast (hcore.literal q
        degree) i) := by
    funext i
    rw [AddressedGate.eval]
    exact avoidPair_contents (by omega) hq _
  have h := hcore.eval q degree bits G (derivative G) hGd
    ((natDegree_derivative_le G).trans (by omega)) hsize hG hG' hbud t bit
  have hc : (avoidCore core q degree).contents (planeBits q G) (avoidCore core q degree).depth =
      (core q degree).contents (fun i : Fin (core q degree).literalCount => (AddressedGate.copy
        i.val).eval
        ((avoidPairSchedule q).contents (planeBits q G) (avoidPairSchedule q).depth)) (core q
          degree).depth :=
    LayerSchedule.routeInto_contents _ _ _ _
  rw [hc, hnext, derivative_map]
  exact h

end Core

end RelativizedClasses
