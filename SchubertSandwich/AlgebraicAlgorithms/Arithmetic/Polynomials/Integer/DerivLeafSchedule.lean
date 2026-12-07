import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivativeBounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdScheduleCorrect

/-! # One derivative-prefix leaf from a source coefficient record -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Keep the input coefficients while computing one iterated derivative. -/
abbrev derivativeLeafFrame (q order : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let D := parallelDerivativeSchedule q order
  (bitSource (n * n)).routeInto (D.carryAlong (n * n))
    (D.carryRoute AddressedGate.copy AddressedGate.copy)

/-- Put the retained source before the derivative when loading the coefficient equations. -/
def derivativeLeafGcdRoute (q order wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if wire < n * n then .copy ((parallelDerivativeSchedule q order).width + wire)
  else .copy (wire - n * n)

/-- Each nonzero derivative-prefix leaf uses one fixed-width GCD. -/
abbrev derivativeLeafSchedule (q size order : ℕ) : LayerSchedule :=
  (derivativeLeafFrame q order).routeInto (integerGcdSchedule q size) (derivativeLeafGcdRoute
    q order)

private theorem derivativeLeafFrame_load {q order : ℕ} (p : ℤ[X])
    (hd : p.natDegree < 2 ^ q) (ho : order < 2 ^ q) :
    let T := derivativeLeafFrame q order
    let P := p.map (Int.castRingHom (Word q))
    let input := polynomialPrefixBits P
    (fun i : Fin (2 * (2 ^ q * 2 ^ q)) =>
      (derivativeLeafGcdRoute q order i.val).eval (T.contents input T.depth)) =
      remainderPairBits p (derivative^[order] p) := by
  intro T P input
  let D := parallelDerivativeSchedule q order
  let n := 2 ^ q
  let B := bitSource (n * n)
  have hframe := B.routeCarryAlong_contents D (n * n) AddressedGate.copy AddressedGate.copy input
  change T.contents input T.depth = _ at hframe
  have e : (fun j : Fin (n * n) => (AddressedGate.copy j.val).eval (B.contents input 0)) = input :=
    funext (bitSource_contents input)
  funext i
  rw [hframe, e]
  by_cases hi : i.val < n * n
  · let j : Fin (n * n) := ⟨i.val, hi⟩
    rw [derivativeLeafGcdRoute, ite_eq_left hi, AddressedGate.eval]
    change (D.carryAlong (n * n)).contents (D.carryInputs input input) D.depth (D.width + j.val) =
      carryInputs input (polynomialPrefixBits ((derivative^[order] p).map (Int.castRingHom
        (Word q)))) i
    rw [D.carryAlong_retained _ _ le_rfl j, carryInputs]
    rw [dite_eq_left (show i.val < 2 ^ q * 2 ^ q from hi)]
  · let j : Fin (n * n) := ⟨i.val - n * n, by have h : i.val < 2 * (n * n) := i.isLt; omega⟩
    obtain ⟨k, bit, h⟩ := exists_block_address j
    have ej : j = polynomialPrefixAddress k bit := Fin.ext h
    rw [derivativeLeafGcdRoute, ite_eq_right hi, AddressedGate.eval]
    change (D.carryAlong (n * n)).contents (D.carryInputs input input) D.depth j.val =
      carryInputs input (polynomialPrefixBits ((derivative^[order] p).map (Int.castRingHom
        (Word q)))) i
    rw [D.carryAlong_core _ _ (j.isLt.trans_le D.resultCount_le), carryInputs,
      dite_eq_right (show ¬ i.val < 2 ^ q * 2 ^ q from hi)]
    change D.contents input D.depth j.val =
      polynomialPrefixBits ((derivative^[order] p).map (Int.castRingHom (Word q))) j
    rw [ej, ← D.eval_eq_contents input (polynomialPrefixAddress k bit),
      parallelIntegerDerivativeSchedule_eval p hd ho, polynomialPrefixBits_at, coeff_map]
    rfl

/-- The resulting coefficient is exactly the integer prefix leaf for a valid nonzero derivative. -/
theorem derivativeLeafSchedule_eval {q size bits degree order : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size)
    (hord : order ≤ degree)
    (hd : degree < 2 ^ q)
    (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    (p : ℤ[X]) (hp : p ≠ 0) (horder : order ≤ p.natDegree)
    (hpdeg : p.natDegree ≤ degree) (hpBits : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits)
    (k bit : Fin (2 ^ q)) :
    (derivativeLeafSchedule q size order).circuit.eval
        (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) (polynomialPrefixAddress k bit) =
      modularBit ((integerGcdPair p (derivative^[order] p) size).coeff k.val : Word q) bit := by
  let r := derivative^[order] p
  have hd' := (natDegree_iterate_derivative p order).trans ((Nat.sub_le _ _).trans hpdeg)
  have hc : p.natDegree + r.natDegree ≤ size := (Nat.add_le_add hpdeg hd').trans hdeg
  have hb (i : ℕ) : |p.coeff i| ≤ (2 : ℤ) ^ (bits + degree * degree) :=
    (hpBits i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    derivativeLeafFrame_load p (hpdeg.trans_lt hd) (hord.trans_lt hd),
      ← LayerSchedule.eval_eq_contents]
  exact integerGcdSchedule_eval hq hs hdet hw hp (integer_iteratedDerivative_ne_zero hp horder) hc
    hb (fun i => integer_iteratedDerivative_coeff_bound hpdeg hpBits order i hord) k bit

/-- The leaf directory reads derivative factors, then routes the retained operand into the first
half. -/
theorem derivativeLeafDirectory {q size order : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (ho : DirectoryNat order) :
    LayerDirectory (fun x => derivativeLeafSchedule (q x) (size x) (order x)) := by
  let n := DirectoryNat.twoPow hq
  let d := n.mul n
  let D := parallelDerivativeDirectory hq ho
  have T : LayerDirectory (fun x => derivativeLeafFrame (q x) (order x)) := by
    apply (LayerDirectory.source d).routeCarryAlong D d
    · intro shape layer wire hf _ hw
      exact .copy hw
    · intro shape layer wire hf _ hw
      exact .copy hw
  apply T.routeInto (integerGcdDirectory hq hs)
  intro shape layer wire hf _ hw
  let W := d.comp hf
  exact .branch (hw.lt W) (.copy ((D.width.comp hf).add hw)) (.copy (hw.sub W))

end RelativizedClasses
