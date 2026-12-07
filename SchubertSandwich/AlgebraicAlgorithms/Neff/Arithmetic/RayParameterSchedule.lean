import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.GeometricRadiusSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PolynomialInverse
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PanelGuard

/-! # Exact rational parameters for the slanted sides -/

namespace PolynomialSystems

/-- The final radius is a positive real number inside the fraction field. -/
theorem fractionGeometricRadius_norm_pos (d : ℕ) (hd : 0 < d) (precision step : ℕ) :
    0 < (fractionGeometricRadius d hd precision step).squaredNumeratorNorm := by
  rw [GaussianFraction.squaredNumeratorNorm_pos_iff, fractionGeometricRadius,
    GaussianFraction.value_mul,
    GaussianFraction.value_pow, GaussianFraction.realQuotient_value,
      GaussianFraction.realQuotient_value]
  have h₀ : (0 : ℚ) < (2 ^ precision : ℕ) := by exact_mod_cast Nat.two_pow_pos precision
  have h₁ : (0 : ℚ) < d := by exact_mod_cast hd
  have h₂ : (0 : ℚ) < (↑((d : ℤ) + 1) : ℚ) := by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
    positivity
  exact mul_ne_zero ((map_ne_zero _).mpr (div_pos (by decide) h₀).ne')
    (pow_ne_zero step ((map_ne_zero _).mpr (div_pos h₂ h₁).ne'))

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- Compute the inverse of the common final geometric radius. -/
abbrev rayParameterDenominator (q depth denominator precision samples : ℕ) : LayerSchedule :=
  (fractionGeometricRadiusSchedule q depth denominator precision samples).routeInto
    (gaussianFractionReciprocalSchedule q) AddressedGate.copy

/-- Each index uses one radius multiplied by the common final-radius inverse. -/
abbrev rayParameterFraction (q depth denominator precision samples index : ℕ) : LayerSchedule :=
  ((fractionGeometricRadiusSchedule q depth denominator precision (index - 1)).parallelPair
    (rayParameterDenominator q depth denominator precision samples)).routeInto
      (gaussianFractionSchedule q .mul) AddressedGate.copy

/-- The first endpoint uses parameter zero. All later indices use their geometric ratio. -/
def rayParameterGather (q index wire : ℕ) : AddressedGate :=
  if index = 0 then .constant (decide (wire = 2 * 2 ^ q)) else .copy wire

/-- Generate the shared-denominator ray parameter from the compact index. -/
abbrev fractionRayParameterSchedule (q depth denominator precision samples index : ℕ)
    : LayerSchedule :=
  (rayParameterFraction q depth denominator precision samples index).routeInto
    (bitSource (F q)) (rayParameterGather q index)

private theorem rayParameterDenominator_eval {q depth d precision samples : ℕ} (hq : 3 ≤ 2 ^ q)
    (hs : samples ≤ 2 ^ depth) (hd : 0 < d) (input : Fin 0 → Bool) (i : Fin (F q)) :
    (rayParameterDenominator q depth d precision samples).circuit.eval input i =
      gaussianFractionRecordBits (fractionGeometricRadius d hd precision samples).inv i := by
  let A := fractionGeometricRadiusSchedule q depth d precision samples
  let R := gaussianFractionReciprocalSchedule q
  let x := fractionGeometricRadius d hd precision samples
  have load : (fun j : Fin R.literalCount => (AddressedGate.copy j.val).eval (A.contents
    input A.depth)) =
      gaussianFractionRecordBits x := by
    funext j
    rw [AddressedGate.eval, ← A.eval_eq_contents input (show Fin A.resultCount from j)]
    exact fractionGeometricRadiusSchedule_eval hq hs hd input j
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change R.contents _ R.depth i.val = _
  rw [load, ← R.eval_eq_contents]
  exact gaussianFractionReciprocalSchedule_eval hq x (fractionGeometricRadius_norm_pos d hd
    precision samples) i

/-- The packed parameter equals the exact rational contour parameter at every used index. -/
theorem fractionRayParameterSchedule_eval {q depth d precision samples index : ℕ} (hq : 3 ≤ 2 ^ q)
    (hS : samples ≤ 2 ^ depth) (hI : index ≤ samples + 1) (hd : 0 < d)
    (input : Fin 0 → Bool) (i : Fin (F q)) :
    (fractionRayParameterSchedule q depth d precision samples index).circuit.eval input i =
      gaussianFractionRecordBits (fractionRayParameter d hd precision samples index) i := by
  let A := fractionGeometricRadiusSchedule q depth d precision (index - 1)
  let B := rayParameterDenominator q depth d precision samples
  let C := gaussianFractionSchedule q .mul
  let R := rayParameterFraction q depth d precision samples index
  let a := fractionGeometricRadius d hd precision (index - 1)
  let b := (fractionGeometricRadius d hd precision samples).inv
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  by_cases hzero : index = 0
  · rw [rayParameterGather, ite_eq_left hzero, AddressedGate.eval, fractionRayParameter,
    ite_eq_left hzero]
    exact (zeroFractionRecord_bit q i).symm
  · rw [rayParameterGather, ite_eq_right hzero, AddressedGate.eval]
    change R.contents input R.depth i.val = _
    rw [← R.eval_eq_contents input i]
    have hpow : index - 1 ≤ 2 ^ depth := by omega
    have load : (fun j : Fin C.literalCount => (AddressedGate.copy j.val).eval
        ((A.parallelPair B).contents input (A.parallelPair B).depth)) =
        binaryBitInputs (gaussianFractionLiteralCount q .mul) (gaussianFractionRecordBits a)
          (gaussianFractionRecordBits b) := by
      have h := LayerSchedule.parallelPair_load (A := A) (B := B) rfl rfl input _ _
        (fractionGeometricRadiusSchedule_eval hq hpow hd input) (rayParameterDenominator_eval
          hq hS hd input)
      funext j
      have hj : j.val < 2 * A.resultCount := (Fin.cast (gaussianFractionLiteralCount q .mul) j).isLt
      exact congrFun h ⟨j.val, hj⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, load,
      ← C.eval_eq_contents,
      fractionRayParameter, ite_eq_right hzero]
    exact gaussianFractionRecord_eval hq .mul a b (fun he => by cases he) i

/-- Index zero and the nonzero radius ratio use the same finite descriptor. -/
theorem fractionRayParameterDirectory {q depth denominator precision samples index : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn depth) (hd : DirectoryNat denominator)
    (hp : DirectoryNat precision) (hs : DirectoryNat samples) (hi : DirectoryNat index) :
    LayerDirectory (fun x => fractionRayParameterSchedule
      (q x) (depth x) (denominator x) (precision x) (samples x) (index x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let A := fractionGeometricRadiusDirectory hq ht hd hp (hi.sub (c 1))
  let B := (fractionGeometricRadiusDirectory hq ht hd hp hs).routeInto
    (gaussianFractionReciprocalDirectory hq) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ a => DirectoryGate.copy a)
  let R := (A.parallelPair B).routeInto (gaussianFractionDirectory hq .mul) (route := fun _ =>
    AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ a => DirectoryGate.copy a)
  apply R.routeInto (LayerDirectory.source ((c 3).mul n))
  intro shape layer wire hf _ hw
  exact .branch ((hi.comp hf).eq (c 0)) (.test (hw.eq ((c 2).mul (n.comp hf)))) (.copy hw)

end RelativizedClasses