import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.BitSourcePair
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorShiftCorrect

/-! # Evaluate both centered coefficient records on the same contour panel -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev panelPolynomialBits (q : ℕ) := gaussianCoefficientCapacity q + 2 ^ q

/-- Pack the two polynomial records as inputs to a shared contour panel. -/
noncomputable def panelPolynomialPair {q : ℕ} (p r : GaussianScaledPolynomial) :
    Fin (2 * panelPolynomialBits q) → Bool :=
  carryInputs
    (polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator)
    (polynomialWithDenominatorBits (r.numerator.map (gaussianWordReduction q)) r.denominator)

/-- The block contains both original polynomials followed by the shared left endpoint. -/
noncomputable def panelShiftInputs {q : ℕ} (p r : GaussianScaledPolynomial) (a : GaussianFraction) :
    Fin (2 * panelPolynomialBits q + 3 * 2 ^ q) → Bool :=
  (bitSource (2 * panelPolynomialBits q)).carryInputs (panelPolynomialPair p r)
    (gaussianFractionRecordBits a)

/-- Both arms retain the same center and read the indicated polynomial. -/
def panelShiftRoute (q : ℕ) (second : Bool) (wire : ℕ) : AddressedGate :=
  let W := panelPolynomialBits q
  if wire < W then .copy ((if second then W else 0) + wire)
  else .copy (W + wire)

/-- One centered coefficient arm loads one polynomial and the shared endpoint. -/
abbrev panelShiftArm (q degree : ℕ) (second : Bool) : LayerSchedule :=
  (bitSource (2 * panelPolynomialBits q + 3 * 2 ^ q)).routeInto
    (taylorShiftSchedule q degree) (panelShiftRoute q second)

/-- The numerator and denominator Taylor polynomials are computed in independent blocks. -/
abbrev panelShiftSchedule (q pDegree rDegree : ℕ) : LayerSchedule :=
  (panelShiftArm q pDegree false).parallelPair (panelShiftArm q rDegree true)

private theorem panelShiftRoute_load {q : ℕ} (p r : GaussianScaledPolynomial) (a : GaussianFraction)
    (second : Bool) :
    let W := panelPolynomialBits q
    let A := bitSource (2 * W + 3 * 2 ^ q)
    (fun i : Fin (W + 3 * 2 ^ q) => (panelShiftRoute q second i.val).eval
      (A.contents (panelShiftInputs p r a) 0)) = taylorShiftInputs (if second then r else p) a := by
  intro W A
  let src := panelShiftInputs (q := q) p r a
  let data := panelPolynomialPair (q := q) p r
  let b := if second then r else p
  let P := polynomialWithDenominatorBits (b.numerator.map (gaussianWordReduction q)) b.denominator
  have hfront (j : Fin (2 * W)) : A.contents src 0 j.val = data j :=
    bitSource_append_first data (gaussianFractionRecordBits a) j
  have hback (j : Fin (3 * 2 ^ q)) :
      A.contents src 0 (2 * W + j.val) = gaussianFractionRecordBits a j :=
    bitSource_append_second data (gaussianFractionRecordBits a) j
  funext i
  unfold panelShiftRoute
  by_cases h : i.val < W
  · let j : Fin W := ⟨i.val, h⟩
    rw [ite_eq_left h, AddressedGate.eval]
    change A.contents src 0 ((if second then W else 0) + j.val) =
      (bitSource W).carryInputs P (gaussianFractionRecordBits a) i
    rw [LayerSchedule.carryInputs, dite_eq_left h, bitSource_contents P j]
    cases second
    · let k : Fin (2 * W) := j.castLE (by omega)
      have hP : data k = P j := by
        change carryInputs _ _ k = _
        rw [carryInputs, dite_eq_left (show k.val < W from h)]
        rfl
      rw [ite_eq_right (by decide : false ≠ true), zero_add]
      exact (hfront k).trans hP
    · let k : Fin (2 * W) := ⟨W + j.val, by have hj := j.isLt; omega⟩
      have hP : data k = P j := by
        change carryInputs _ _ k = _
        rw [carryInputs, dite_eq_right (show ¬ k.val < W by change ¬ W + j.val < W; omega)]
        congr 1
        exact Fin.ext (Nat.add_sub_cancel_left _ _)
      exact (hfront k).trans hP
  · let j : Fin (3 * 2 ^ q) := ⟨i.val - W, by have he := i.isLt; omega⟩
    rw [ite_eq_right h, AddressedGate.eval]
    change A.contents src 0 (W + i.val) = (bitSource W).carryInputs P (gaussianFractionRecordBits
      a) i
    rw [LayerSchedule.carryInputs, dite_eq_right h]
    have e : W + i.val = 2 * W + j.val := by change _ = 2 * W + (i.val - W); omega
    rw [e]
    exact hback j

private theorem panelShiftArm_eval {q degree : ℕ} (hq : 2 ≤ q) (hdegree : degree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (a : GaussianFraction) (second : Bool)
    (h : (if second then r else p).numerator.natDegree ≤ degree) (i : Fin (panelPolynomialBits q)) :
    let b := (if second then r else p).taylorCommonDenominator a degree
    (panelShiftArm q degree second).circuit.eval (panelShiftInputs p r a) i =
      polynomialWithDenominatorBits (b.numerator.map (gaussianWordReduction q)) b.denominator
        i := by
  intro b
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, panelShiftRoute_load,
    ← LayerSchedule.eval_eq_contents]
  exact taylorShiftSchedule_eval hq hdegree _ a h i

/-- The left output is the centered integrand numerator. -/
theorem panelShiftSchedule_first {q pDegree rDegree : ℕ} (hq : 2 ≤ q)
    (hp : pDegree < taylorBankHalf q) (p r : GaussianScaledPolynomial)
    (a : GaussianFraction) (h : p.numerator.natDegree ≤ pDegree) (i : Fin (panelPolynomialBits q)) :
    let b := p.taylorCommonDenominator a pDegree
    (panelShiftSchedule q pDegree rDegree).circuit.eval (panelShiftInputs p r a)
      (i.castLE (Nat.le_add_right _ _)) =
      polynomialWithDenominatorBits (b.numerator.map (gaussianWordReduction q)) b.denominator
        i := by
  intro b
  rw [LayerSchedule.parallelPair_left (a := panelShiftArm q pDegree false)
    (b := panelShiftArm q rDegree true) rfl]
  exact panelShiftArm_eval hq hp p r a false h i

/-- The right output is the centered denominator polynomial. -/
theorem panelShiftSchedule_second {q pDegree rDegree : ℕ} (hq : 2 ≤ q)
    (hr : rDegree < taylorBankHalf q) (p r : GaussianScaledPolynomial)
    (a : GaussianFraction) (h : r.numerator.natDegree ≤ rDegree) (i : Fin (panelPolynomialBits q)) :
    let b := r.taylorCommonDenominator a rDegree
    (panelShiftSchedule q pDegree rDegree).circuit.eval (panelShiftInputs p r a)
      ⟨panelPolynomialBits q + i.val, Nat.add_lt_add_left i.isLt _⟩ =
      polynomialWithDenominatorBits (b.numerator.map (gaussianWordReduction q)) b.denominator
        i := by
  intro b
  rw [LayerSchedule.parallelPair_right (a := panelShiftArm q pDegree false)
    (b := panelShiftArm q rDegree true) rfl]
  exact panelShiftArm_eval hq hr p r a true h i

private theorem panelShiftArmDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q)
    (hd : DirectoryNat degree) (second : Bool) :
    LayerDirectory (fun x => panelShiftArm (q x) (degree x) second) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let W := ((c 2).mul (n.mul n)).add n
  let src := ((c 2).mul W).add ((c 3).mul n)
  apply (LayerDirectory.source src).routeInto (taylorShiftDirectory hq hd)
  intro shape layer wire hs _ hw
  let w := W.comp hs
  cases second
  · exact .branch (hw.lt w) (.copy ((c 0).add hw)) (.copy (w.add hw))
  · exact .branch (hw.lt w) (.copy (w.add hw)) (.copy (w.add hw))

/-- Both compact instruction tables are available on the same panel input. -/
theorem panelShiftDirectory {q pDegree rDegree : List Bool → ℕ} (hq : UnaryFn q)
    (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree) :
    LayerDirectory (fun x => panelShiftSchedule (q x) (pDegree x) (rDegree x)) :=
  (panelShiftArmDirectory hq hp false).parallelPair (panelShiftArmDirectory hq hr true)

end RelativizedClasses
