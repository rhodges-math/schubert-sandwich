import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.NumeratorComponents
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.ScaledPolynomialProductArm
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Differentiate the integer coordinate planes and retain the common denominator -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

private abbrev N (q : ℕ) := 2 ^ q
private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q
private abbrev Word (q : ℕ) := ZMod (2 ^ (N q))

/-- Each padded derivative gets a single dense numerator plane. -/
def momentDerivativeRoute (q wire : ℕ) : AddressedGate :=
  let D := parallelDerivativeSchedule q 1
  let j := wire % D.width
  if j < N q * N q then .copy (wire / D.width * (N q * N q) + j)
  else .constant false

/-- Compute both coefficient planes in parallel and retain the denominator word. -/
abbrev momentDerivativeFrame (q : ℕ) : LayerSchedule :=
  let D := (parallelDerivativeSchedule q 1).replicate 2
  (bitSource (W q)).routeInto (D.carryAlong (N q))
    (D.carryRoute (momentDerivativeRoute q) (fun i => .copy (gaussianCoefficientCapacity q + i)))

private theorem momentDerivativeRoute_load {q degree : ℕ} {p : GaussianScaledPolynomial}
    (hd : p.numerator.natDegree ≤ degree) :
    let S := bitSource (W q)
    let D := parallelDerivativeSchedule q 1
    let P := fun row : Fin 2 => p.integerComponentNumerator (decide (row.val = 1)) degree
    let args := fun row : Fin 2 => polynomialPrefixBits ((P row).map (Int.castRingHom (Word q)))
    (fun i : Fin (2 * D.width) => (momentDerivativeRoute q i.val).eval
      (S.contents (scaledPolynomialRecordBits p) 0)) = D.packBlocks args := by
  intro S D P args
  let g := gaussianCoefficientCapacity q
  let n := N q
  let input := scaledPolynomialRecordBits (q := q) p
  have planes := gaussianPolynomialBits_integerComponents (q := q) p hd
  funext j
  obtain ⟨axis, bit, e⟩ := exists_block_address j
  rw [show j = ⟨axis.val * D.width + bit.val, block_address_lt axis bit⟩ from Fin.ext e]
  change (if (axis.val * D.width + bit.val) % D.width < n * n then
    AddressedGate.copy ((axis.val * D.width + bit.val) / D.width * (n * n) +
      (axis.val * D.width + bit.val) % D.width) else .constant false).eval
    (S.contents input 0) = _
  simp only [LayerSchedule.packBlocks, block_address_div axis bit, block_address_mod axis bit]
  by_cases hb : bit.val < n * n
  · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval]
    let b : Fin (n * n) := ⟨bit.val,hb⟩
    let i : Fin g := ⟨axis.val * (n * n) + b.val, by
      have hi := block_address_lt axis b
      exact hi⟩
    let wide : Fin (W q) := i.castLE (Nat.le_add_right _ _)
    have read := bitSource_contents input wide
    have eq := polynomialWithDenominatorBits_numerator
      (p.numerator.map (gaussianWordReduction q)) p.denominator i
    change input wide = _ at eq
    rw [eq, planes] at read
    refine read.trans ?_
    change carryInputs (polynomialPrefixBits ((p.integerComponentNumerator false degree).map
      (Int.castRingHom (Word q))))
      (polynomialPrefixBits ((p.integerComponentNumerator true degree).map (Int.castRingHom
        (Word q)))) i =
      args axis b
    fin_cases axis
    · change carryInputs _ _ (⟨0 * (n*n) + b.val, _⟩ : Fin (2 * (n * n))) = _
      simp only [carryInputs, zero_mul, zero_add, dite_eq_left b.isLt]
      rfl
    · change carryInputs _ _ (⟨1 * (n*n) + b.val, _⟩ : Fin (2 * (n * n))) = _
      simp only [carryInputs, one_mul, dite_eq_right (show ¬n*n + b.val < n*n by omega),
        Nat.add_sub_cancel_left]
      rfl
  · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

/-- Both evaluated derivative planes and the retained denominator are individually readable. -/
theorem momentDerivativeFrame_reads {q degree : ℕ} (hq : 1 < N q)
    {p : GaussianScaledPolynomial} (hd : p.numerator.natDegree ≤ degree) (hwidth : degree < N q) :
    let B := momentDerivativeFrame q
    let D := parallelDerivativeSchedule q 1
    let input := scaledPolynomialRecordBits (q := q) p
    let P := fun row : Fin 2 => p.integerComponentNumerator (decide (row.val = 1)) degree
    (∀ (axis : Fin 2) (k bit : Fin (N q)),
      B.contents input B.depth (axis.val * D.width + (k.val * N q + bit.val)) =
        modularBit ((P axis).derivative.coeff k.val : Word q) bit) ∧
      (∀ bit : Fin (N q),
        B.contents input B.depth (2 * D.width + bit.val) = modularBit (p.denominator : Word
          q) bit) := by
  intro B D input P
  let S := bitSource (W q)
  let C := D.replicate 2
  let args := fun row : Fin 2 => polynomialPrefixBits ((P row).map (Int.castRingHom (Word q)))
  let den := modularBit (p.denominator : Word q)
  have denRead : (fun i : Fin (N q) => (AddressedGate.copy (gaussianCoefficientCapacity q +
    i.val)).eval
      (S.contents input 0)) = den := by
    funext i
    rw [AddressedGate.eval]
    let j : Fin (W q) := ⟨gaussianCoefficientCapacity q + i.val, Nat.add_lt_add_left i.isLt _⟩
    exact (bitSource_contents input j).trans
      (polynomialDenominatorBits_read (p.numerator.map (gaussianWordReduction q)) p.denominator i)
  have run := S.routeCarryAlong_contents C (N q) (momentDerivativeRoute q)
    (fun i => .copy (gaussianCoefficientCapacity q + i)) input
  have read := momentDerivativeRoute_load (q := q) hd
  rw [read, denRead] at run
  change B.contents input B.depth = _ at run
  rw [run]
  constructor
  · intro axis k bit
    let j := polynomialPrefixAddress k bit
    let i := j.castLE D.resultCount_le
    let w : Fin C.width := ⟨axis.val * D.width + i.val, block_address_lt axis i⟩
    have e := C.carryAlong_core (D.packBlocks args) den (step := C.depth) (wire := w.val) w.isLt
    refine e.trans ?_
    have f := D.replicate_contents args D.depth axis i
    refine f.trans ?_
    have g := parallelIntegerDerivativeSchedule_eval (P axis)
      ((GaussianScaledPolynomial.integerComponentNumerator_natDegree_le hd _).trans_lt
        hwidth) hq k bit
    rw [LayerSchedule.eval_eq_contents, Function.iterate_one] at g
    exact g
  · intro i
    exact C.carryAlong_retained _ _ le_rfl i

/-- The derivative arm and the retained denominator both have compact addresses. -/
theorem momentDerivativeFrameDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => momentDerivativeFrame (q x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let B := n.mul n
  let G := (c 2).mul B
  let W' := G.add n
  let D := parallelDerivativeDirectory hq (c 1)
  apply (LayerDirectory.source W').routeCarryAlong (D.replicate (c 2)) n
  · intro shape layer wire hs _ hw
    let w := D.width.comp hs
    let j := hw.mod w
    let b := B.comp hs
    exact .branch (j.lt b) (.copy (((hw.div w).mul b).add j)) (.constant false)
  · intro shape layer wire hs _ hw
    exact .copy ((G.comp hs).add hw)

end RelativizedClasses
