import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionComposition
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.ImaginaryUnitSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.RealFractionConstants
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.MachinPiSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PolynomialInverse
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PanelGuard

/-! # The exact inverse of the contour normalization 2i times the finite Machin sum -/

namespace PolynomialSystems

/-- The chosen Machin sum is positive, so its nonzero imaginary multiple has an inverse. -/
theorem machinContourNormalizer_norm_pos (precision depth : ℕ) (h : precision + 2 ≤ 2 ^ depth) :
    0 < ((GaussianFraction.ofInt 0 2).mul (machinPiFraction (precision + 2)
      depth)).squaredNumeratorNorm := by
  rw [GaussianFraction.squaredNumeratorNorm_pos_iff, GaussianFraction.value_mul,
    GaussianFraction.value_ofInt, machinPiFraction_value _ _ h]
  apply mul_ne_zero
  · intro hc
    have hm := congrArg QuadraticAlgebra.im hc
    change ((2 : ℤ) : ℚ) = 0 at hm
    norm_num at hm
  · apply (map_ne_zero (algebraMap ℚ GaussianRational)).mpr
    have hp := (rationalPiApproximation_dyadicError precision).2
    have hp' : 2 < rationalPiApproximation (precision + 2) := by exact_mod_cast hp
    exact (lt_trans (by decide : (0 : ℚ) < 2) hp').ne'

private theorem twice_imaginaryUnit_mul (x : GaussianFraction) :
    (GaussianFraction.ofInt 2 0).mul ((GaussianFraction.ofInt 0 1).mul x) = (GaussianFraction.ofInt
      0 2).mul x := by
  cases x
  simp [GaussianFraction.mul, GaussianFraction.ofInt]

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The Machin approximation is read as a pure imaginary fraction. -/
abbrev imaginaryPiSchedule (q depth precision : ℕ) : LayerSchedule :=
  (machinPiSchedule q depth (precision + 2)).routeInto (imaginaryUnitFractionSchedule q true)
    AddressedGate.copy

/-- The real scale is two, followed by one exact reciprocal. -/
abbrev machinContourNormalizerSchedule (q depth precision : ℕ) : LayerSchedule :=
  (combineGaussianFractions q .mul (realFractionConstantSchedule q 2 1) (imaginaryPiSchedule q depth
    precision)).routeInto
    (gaussianFractionReciprocalSchedule q) AddressedGate.copy

private theorem imaginaryPiSchedule_eval {q t precision : ℕ} (hq : 3 ≤ 2 ^ q) (ht : t ≤ q)
    (hW : 2 * (precision + 2) + 1 < 2 ^ q) (input : Fin 0 → Bool) (i : Fin (F q)) :
    (imaginaryPiSchedule q t precision).circuit.eval input i =
      gaussianFractionRecordBits ((GaussianFraction.ofInt 0 1).mul (machinPiFraction (precision
        + 2) t)) i := by
  let A := machinPiSchedule q t (precision + 2)
  let I := imaginaryUnitFractionSchedule q true
  let x := machinPiFraction (precision + 2) t
  have load : (fun k : Fin I.literalCount => (AddressedGate.copy k.val).eval (A.contents
    input A.depth)) =
      gaussianFractionRecordBits x := by
    funext k
    exact (A.eval_eq_contents input k).symm.trans (machinPiSchedule_eval hq ht hW input k)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change I.contents _ I.depth i.val = _
  rw [load, ← I.eval_eq_contents]
  exact imaginaryUnitFractionSchedule_eval hq true x i

/-- The normalizer contains precisely the unreduced inverse used in the contour arithmetic. -/
theorem machinContourNormalizerSchedule_eval {q t precision : ℕ} (hq : 3 ≤ 2 ^ q)
    (ht : t ≤ q) (hp : precision + 2 ≤ 2 ^ t) (hW : 2 * (precision + 2) + 1 < 2 ^ q)
    (input : Fin 0 → Bool) (i : Fin (F q)) :
    (machinContourNormalizerSchedule q t precision).circuit.eval input i =
      gaussianFractionRecordBits ((GaussianFraction.ofInt 0 2).mul (machinPiFraction (precision +
        2) t)).inv i := by
  let A := realFractionConstantSchedule q 2 1
  let B := imaginaryPiSchedule q t precision
  let C := combineGaussianFractions q .mul A B
  let D := gaussianFractionReciprocalSchedule q
  let pi := machinPiFraction (precision + 2) t
  let x := GaussianFraction.ofInt 2 0
  let y := (GaussianFraction.ofInt 0 1).mul pi
  let z := (GaussianFraction.ofInt 0 2).mul pi
  have load : (fun k : Fin D.literalCount => (AddressedGate.copy k.val).eval (C.contents
    input C.depth)) =
      gaussianFractionRecordBits z := by
    funext k
    have hc := combineGaussianFractions_eval (A := A) (B := B) hq rfl rfl rfl input x y .mul
      (fun j => realFractionConstantSchedule_eval (q := q) (numerator := 2)
        (by decide : 0 < (1 : ℕ)) input j)
      (imaginaryPiSchedule_eval hq ht hW input) (fun e => by cases e) k
    exact (C.eval_eq_contents input k).symm.trans
      (hc.trans (congrArg (fun f => gaussianFractionRecordBits f k)
        (PolynomialSystems.twice_imaginaryUnit_mul pi)))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change D.contents _ D.depth i.val = _
  rw [load, ← D.eval_eq_contents]
  exact gaussianFractionReciprocalSchedule_eval hq z (machinContourNormalizer_norm_pos
    precision t hp) i

/-- All wire addresses are determined by the precision and the two fixed Machin bases. -/
theorem machinContourNormalizerDirectory {q depth precision : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn depth) (hp : DirectoryNat precision) :
    LayerDirectory (fun x => machinContourNormalizerSchedule (q x) (depth x) (precision x)) := by
  let c := DirectoryNat.constant
  let A := realFractionConstantDirectory hq (c 2) (c 1)
  let B := (machinPiDirectory hq ht (hp.add (c 2))).routeInto (imaginaryUnitFractionDirectory hq
    true) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ i => DirectoryGate.copy i)
  exact (combineGaussianFractionsDirectory hq .mul A B).routeInto
    (gaussianFractionReciprocalDirectory hq)
    (fun {_shape _layer _wire} _ _ i => .copy i)

end RelativizedClasses
