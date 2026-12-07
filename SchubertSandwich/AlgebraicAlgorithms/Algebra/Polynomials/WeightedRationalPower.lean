import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.ProductCorrect
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.WeightedPowerOutput
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ModReduction
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.PolynomialOperations
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.ScaledPowerDenominator

/-! # A homogeneous polynomial sum with a separate common denominator -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The three input polynomials are followed by the original and scaling denominator words. -/
noncomputable def weightedRationalPowerInputs {q : ℕ} (L p : GaussianModPolynomial q)
    (d e : Word q) :
    Fin ((taylorPowerSource q).width + 2 * 2 ^ q) → Bool :=
  (taylorPowerSource q).carryInputs (taylorPowerInputs L (taylorDenominatorBasis e) p)
    (carryInputs (modularBit d) (modularBit e))

/-- Produce the dense weighted numerator while keeping both original denominator words. -/
abbrev weightedRationalPowerNumeratorFrame (q degree : ℕ) : LayerSchedule :=
  let T := taylorPowerSource q
  let S := weightedPowerSchedule q degree
  (bitSource (T.width + 2 * 2 ^ q)).routeInto (S.carryAlong (2 * 2 ^ q))
    (S.carryRoute AddressedGate.copy (fun wire => .copy (T.width + wire)))

/-- Compute the common denominator and retain the finished numerator. -/
abbrev weightedRationalPowerDenominatorFrame (q degree : ℕ) : LayerSchedule :=
  let S := weightedPowerSchedule q degree
  let D := scaledPowerDenominator q degree
  (weightedRationalPowerNumeratorFrame q degree).routeInto (D.carryAlong
    (gaussianCoefficientCapacity q))
    (D.carryRoute (fun wire => .copy (S.width + wire)) AddressedGate.copy)

/-- The result uses the common numerator-prefix and denominator-suffix representation. -/
def weightedRationalPowerGather (q degree wire : ℕ) : AddressedGate :=
  if wire < gaussianCoefficientCapacity q then .copy ((scaledPowerDenominator q degree).width
    + wire)
  else .copy (wire - gaussianCoefficientCapacity q)

/-- The Taylor translation and the geometric sum share this degree-indexed circuit. -/
abbrev weightedRationalPower (q degree : ℕ) : LayerSchedule :=
  (weightedRationalPowerDenominatorFrame q degree).routeInto
    (bitSource (gaussianCoefficientCapacity q + 2 ^ q)) (weightedRationalPowerGather q degree)

private theorem weightedRationalPowerSource_core {q : ℕ}
    (L p : GaussianModPolynomial q) (d e : Word q) (i : Fin (taylorPowerSource q).literalCount) :
    (bitSource ((taylorPowerSource q).width + 2 * 2 ^ q)).contents
      (weightedRationalPowerInputs L p d e) 0 i.val = taylorPowerInputs L (taylorDenominatorBasis
        e) p i := by
  let T := taylorPowerSource q
  have hw := i.isLt.trans_le T.literalCount_le
  let j : Fin (T.width + 2 * 2 ^ q) := i.castLE (T.literalCount_le.trans (Nat.le_add_right _ _))
  change (bitSource _).contents _ 0 j.val = _
  rw [bitSource_contents]
  change (if h : i.val < T.width then T.contents (taylorPowerInputs L (taylorDenominatorBasis e) p)
    0 i.val else carryInputs (modularBit d) (modularBit e) ⟨i.val - T.width, by omega⟩) = _
  rw [dite_eq_left hw]
  exact bitSource_contents _ i

private theorem weightedRationalPowerSource_side {q : ℕ}
    (L p : GaussianModPolynomial q) (d e : Word q) (i : Fin (2 * 2 ^ q)) :
    (bitSource ((taylorPowerSource q).width + 2 * 2 ^ q)).contents
      (weightedRationalPowerInputs L p d e) 0 ((taylorPowerSource q).width + i.val) =
        carryInputs (modularBit d) (modularBit e) i := by
  let T := taylorPowerSource q
  let j : Fin (T.width + 2 * 2 ^ q) := ⟨T.width + i.val, Nat.add_lt_add_left i.isLt _⟩
  change (bitSource _).contents _ 0 j.val = _
  rw [bitSource_contents]
  change (if h : T.width + i.val < T.width then T.contents (taylorPowerInputs L
    (taylorDenominatorBasis e) p)
    0 (T.width + i.val) else carryInputs (modularBit d) (modularBit e) ⟨T.width + i.val - T.width,
      by omega⟩) = _
  rw [dite_eq_right (show ¬ T.width + i.val < T.width by omega)]
  exact congrArg (carryInputs (modularBit d) (modularBit e)) (Fin.ext (Nat.add_sub_cancel_left _ _))

private theorem weightedRationalPowerNumeratorFrame_run {q degree : ℕ}
    (hq : 2 ≤ q) (hdeg : degree < taylorBankHalf q) (L p : GaussianModPolynomial q) (d e : Word q)
    (hout : (weightedPowerSumMod degree p e L).natDegree < taylorBankHalf q) :
    let F := weightedRationalPowerNumeratorFrame q degree
    let S := weightedPowerSchedule q degree
    let args := weightedRationalPowerInputs L p d e
    (∀ i : Fin (gaussianCoefficientCapacity q), F.contents args F.depth i.val =
      gaussianPolynomialBits (weightedPowerSumMod degree p e L) i) ∧
      ∀ j : Fin (2 * 2 ^ q), F.contents args F.depth (S.width + j.val) =
        carryInputs (modularBit d) (modularBit e) j := by
  intro F S args
  let T := taylorPowerSource q
  let source := bitSource (T.width + 2 * 2 ^ q)
  have hrun := source.routeCarryAlong_contents S (2 * 2 ^ q) AddressedGate.copy
    (fun wire => .copy (T.width + wire)) args
  change F.contents args F.depth = _ at hrun
  rw [hrun, show (fun i : Fin S.literalCount => AddressedGate.copy i.val |>.eval (source.contents
    args 0)) =
    taylorPowerInputs L (taylorDenominatorBasis e) p from
      funext (weightedRationalPowerSource_core L p d e),
    show (fun i : Fin (2 * 2 ^ q) => AddressedGate.copy (T.width + i.val) |>.eval
      (source.contents args 0)) =
      carryInputs (modularBit d) (modularBit e) from funext (weightedRationalPowerSource_side
        L p d e)]
  constructor
  · intro i
    rw [S.carryAlong_core _ _ (i.isLt.trans_le S.resultCount_le), ← S.eval_eq_contents]
    exact weightedPowerSchedule_eval hq hdeg p e L hout i
  · intro j
    exact S.carryAlong_retained _ _ le_rfl j

private theorem weightedRationalFrame_run {q degree : ℕ}
    (hq : 2 ≤ q) (hdeg : degree < taylorBankHalf q) (L p : GaussianModPolynomial q) (d e : Word q)
    (hout : (weightedPowerSumMod degree p e L).natDegree < taylorBankHalf q) :
    let F := weightedRationalPowerDenominatorFrame q degree
    let D := scaledPowerDenominator q degree
    let args := weightedRationalPowerInputs L p d e
    (∀ i : Fin (gaussianCoefficientCapacity q), F.contents args F.depth (D.width + i.val) =
      gaussianPolynomialBits (weightedPowerSumMod degree p e L) i) ∧
      ∀ j : Fin (2 ^ q), F.contents args F.depth j.val = modularBit (d * e ^ degree) j := by
  intro F D args
  let S := weightedPowerSchedule q degree
  let T := weightedRationalPowerNumeratorFrame q degree
  obtain ⟨hnum, hden⟩ := weightedRationalPowerNumeratorFrame_run hq hdeg L p d e hout
  have hrun := T.routeCarryAlong_contents D (gaussianCoefficientCapacity q)
    (fun wire => .copy (S.width + wire)) AddressedGate.copy args
  change F.contents args F.depth = _ at hrun
  rw [hrun, show (fun i : Fin D.literalCount => AddressedGate.copy (S.width + i.val) |>.eval
      (T.contents args T.depth)) = carryInputs (modularBit d) (modularBit e) from funext hden,
    show (fun i : Fin (gaussianCoefficientCapacity q) => AddressedGate.copy i.val |>.eval
      (T.contents args T.depth)) = gaussianPolynomialBits (weightedPowerSumMod degree p e L)
        from funext hnum]
  constructor
  · intro i
    exact D.carryAlong_retained _ _ le_rfl i
  · intro j
    rw [D.carryAlong_core _ _ (j.isLt.trans_le D.resultCount_le), ← D.eval_eq_contents]
    have hlt : taylorBankHalf q ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact scaledPowerDenominator_eval (hdeg.trans_le hlt) d e j

/-- Both components are the exact common-denominator weighted sum over modular words. -/
theorem weightedRationalPower_eval {q degree : ℕ}
    (hq : 2 ≤ q) (hdeg : degree < taylorBankHalf q) (L p : GaussianModPolynomial q) (d e : Word q)
    (hout : (weightedPowerSumMod degree p e L).natDegree < taylorBankHalf q)
    (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    (weightedRationalPower q degree).circuit.eval (weightedRationalPowerInputs L p d e) i =
      polynomialWithDenominatorBits (weightedPowerSumMod degree p e L) (d * e ^ degree) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  obtain ⟨hnum, hden⟩ := weightedRationalFrame_run hq hdeg L p d e hout
  simp only [weightedRationalPowerGather, polynomialWithDenominatorBits]
  by_cases hi : i.val < gaussianCoefficientCapacity q
  · rw [ite_eq_left hi, dite_eq_left hi, AddressedGate.eval]
    exact hnum ⟨i.val, hi⟩
  · rw [ite_eq_right hi, dite_eq_right hi, AddressedGate.eval]
    exact hden ⟨i.val - gaussianCoefficientCapacity q, by have h := i.isLt; omega⟩

/-- The integer homogeneous translation is the first specialization. -/
theorem taylorCommonDenominatorSchedule_eval {q degree : ℕ} (hq : 2 ≤ q) (hdeg : degree <
    taylorBankHalf q)
    (p : GaussianScaledPolynomial) (a : GaussianFraction) (hp : p.numerator.natDegree ≤ degree)
    (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    let L := taylorLinearBasis a.denominator (gaussianWordReduction q ⟨a.real, a.imag⟩)
    let f := p.taylorCommonDenominator a degree
    (weightedRationalPower q degree).circuit.eval
      (weightedRationalPowerInputs L (p.numerator.map (gaussianWordReduction q)) p.denominator
        a.denominator) i =
      polynomialWithDenominatorBits (f.numerator.map (gaussianWordReduction q)) f.denominator
        i := by
  intro L f
  have he := taylorPowerSum_eq (p := p) a q hp
  have h := (natDegree_map_le (f := gaussianWordReduction q)).trans
    (GaussianScaledPolynomial.taylorCommonDenominator_natDegree_le p a degree)
  rw [weightedRationalPower_eval hq hdeg L _ _ _ (by rw [he]; exact h.trans_lt hdeg), he]
  congr 1
  simp only [f, GaussianScaledPolynomial.taylorCommonDenominator, Nat.cast_mul, Nat.cast_pow]

/-- The same addressed schedule works for every homogeneous sum with the given degree. -/
theorem weightedRationalPowerDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q)
    (hd : DirectoryNat degree) :
    LayerDirectory (fun x => weightedRationalPower (q x) (degree x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let G := (c 2).mul (n.mul n)
  let T := (c 3).mul G
  let N := (c 2).mul n
  let S := weightedPowerDirectory hq hd
  let D := scaledPowerDenominatorDirectory hq hd
  have num : LayerDirectory (fun x => weightedRationalPowerNumeratorFrame (q x) (degree x)) := by
    apply (LayerDirectory.source (T.add N)).routeCarryAlong S N
    · intro shape layer wire hs _ hw
      exact .copy hw
    · intro shape layer wire hs _ hw
      exact .copy ((T.comp hs).add hw)
  have den : LayerDirectory (fun x => weightedRationalPowerDenominatorFrame (q x) (degree x)) := by
    apply num.routeCarryAlong D G
    · intro shape layer wire hs _ hw
      exact .copy ((S.width.comp hs).add hw)
    · intro shape layer wire hs _ hw
      exact .copy hw
  apply den.routeInto (LayerDirectory.source (G.add n))
  intro shape layer wire hs _ hw
  let g := G.comp hs
  exact .branch (hw.lt g) (.copy ((D.width.comp hs).add hw)) (.copy (hw.sub g))

end RelativizedClasses
