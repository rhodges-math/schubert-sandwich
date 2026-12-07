import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairReadout

/-! # Composing two Gaussian fraction arithmetic arms -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- Combine the two output records as the inputs of one checked Gaussian arithmetic step. -/
abbrev combineGaussianFractions (q : ℕ) (op : GaussianFractionOperation) (A B : LayerSchedule)
    : LayerSchedule :=
  (A.parallelPair B).routeInto (gaussianFractionSchedule q op) AddressedGate.copy

/-- A binary arithmetic step consumes exactly the independently evaluated fraction words. -/
theorem combineGaussianFractions_eval {q : ℕ} (hq : 3 ≤ 2 ^ q)
    {A B : LayerSchedule} (h : B.literalCount = A.literalCount)
    (hA : A.resultCount = F q) (hB : B.resultCount = F q)
    (input : Fin A.literalCount → Bool) (x y : GaussianFraction) (op : GaussianFractionOperation)
    (hx : ∀ j : Fin (F q), A.circuit.eval input (j.cast hA.symm) = gaussianFractionRecordBits x j)
    (hy : ∀ j : Fin (F q), B.circuit.eval (input ∘ Fin.cast h) (j.cast hB.symm)
      = gaussianFractionRecordBits y j)
    (hn : op = .reciprocal → 0 < x.squaredNumeratorNorm) (i : Fin (F q)) :
    (combineGaussianFractions q op A B).circuit.eval input i =
      gaussianFractionRecordBits (match op with
        | .add => x.add y
        | .mul => x.mul y
        | .reciprocal => x.inv) i := by
  let G := gaussianFractionSchedule q op
  let C := A.parallelPair B
  let left := gaussianFractionRecordBits (q := q) x
  let right := gaussianFractionRecordBits (q := q) y
  have read := LayerSchedule.parallelPair_load (A := A) (B := B) h (hB.trans hA.symm) input
    (fun j => left (j.cast hA)) (fun j => right (j.cast hA))
    (fun j => hx (j.cast hA)) (fun j => hy (j.cast hB))
  have eq : G.literalCount = 2 * A.resultCount := (gaussianFractionLiteralCount q op).trans
    (congrArg (2 * ·) hA.symm)
  have load : (fun k : Fin G.literalCount => (AddressedGate.copy k.val).eval (C.contents
    input C.depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q op) left right := by
    funext k
    refine (congrFun read (k.cast eq)).trans ?_
    simp only [binaryBitInputs, carryInputs, Fin.val_cast]
    by_cases e : k.val < F q
    · rw [dite_eq_left e, dite_eq_left (hA.symm ▸ e)]
      rfl
    · rw [dite_eq_right e, dite_eq_right (hA.symm ▸ e)]
      congr 1
      apply Fin.ext
      change k.val - A.resultCount = k.val - F q
      rw [hA]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change G.contents _ G.depth i.val = _
  rw [load, ← G.eval_eq_contents]
  cases op <;> exact gaussianFractionRecord_eval hq _ x y hn i

/-- Both independent arms and the combining step retain a compact descriptor. -/
theorem combineGaussianFractionsDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    (op : GaussianFractionOperation) {A B : List Bool → LayerSchedule}
    (hA : LayerDirectory A) (hB : LayerDirectory B) :
    LayerDirectory (fun x => combineGaussianFractions (q x) op (A x) (B x)) :=
  (hA.parallelPair hB).routeInto (gaussianFractionDirectory hq op)
    (fun {_shape _layer _wire} _ _ i => .copy i)

end RelativizedClasses
