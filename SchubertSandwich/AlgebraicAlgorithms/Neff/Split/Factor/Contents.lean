import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Assembly
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Bound

/-! # Factors layer: contents of the whole schedule

The output wires of `factorSchedule` are the record bits of
`factorChild (rationalNeffFactor k (gaussianMomentStream a)) k prec`, where `a` lists the exact
moment records `0, …, k` of the arms. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Pointwise form of `routeInto_contents`; it avoids unifying the route's binder types. -/
theorem factor_routeInto_contents_pt {s t : LayerSchedule} (route : ℕ → AddressedGate)
    (input : Fin s.literalCount → Bool) (next : Fin t.literalCount → Bool)
    (h : ∀ i : Fin t.literalCount, (route i.val).eval (s.contents input s.depth) = next i) (i : ℕ) :
    (s.routeInto t route).contents input (s.routeInto t route).depth i = t.contents next
      t.depth i := by
  have e : (s.routeInto t route).contents input (s.routeInto t route).depth =
      t.contents (fun i : Fin t.literalCount => (route i.val).eval (s.contents input s.depth))
        t.depth :=
    LayerSchedule.routeInto_contents s t route input
  rw [e, show (fun i : Fin t.literalCount => (route i.val).eval (s.contents input s.depth))
    = next from
    _root_.funext h]

/-- The moment records read by the Newton bank. -/
noncomputable abbrev factorMoments (d r c m : ℕ) (side : Bool) (rec : GaussianScaledPolynomial)
    (z : GaussianFraction) (band : ℕ) (hd : 0 < d) (k : ℕ) : Fin (k + 1) → GaussianFraction :=
  fun j => factorMoment d r c m side rec z band hd j.val

/-- The recovered (unrounded) factor. -/
noncomputable abbrev factorPolynomial (d r c m : ℕ) (side : Bool) (rec : GaussianScaledPolynomial)
    (z : GaussianFraction) (band : ℕ) (hd : 0 < d) (k : ℕ) : ℚ[X] :=
  rationalNeffFactor k (gaussianMomentStream (factorMoments d r c m side rec z band hd k))

/-- Every output wire of the Factors schedule. -/
theorem factorSchedule_contents {q d k r c m : ℕ} (side : Bool) (band : ℕ) (hd : 0 < d) (hq : 4 ≤ q)
    (hW : factorMomentWords d r c m < taylorBankHalf q) (hk : k ≤ d)
    (rec : GaussianScaledPolynomial) (hrec : rec.numerator.natDegree ≤ d) (z : GaussianFraction)
    (x0 slopeValue : ℚ) (hz : z.value = algebraMap ℚ GaussianRational x0)
    (hs : (factorSlope d band hd).value = algebraMap ℚ GaussianRational slopeValue)
    (hband : 2 * band + 1 < 2 ^ (2 ^ q)) (hslope : 2 * d * (2 * d + 1) < 2 ^ (2 ^ q))
    (havoid :
      let triangle := neffSplitTriangle side (x0 : ℝ)
        (neffGeometricRadius (factorBudget d r c m).denominator (factorBudget d r c m).startBits
          (factorBudget d r c m).samples) (slopeValue : ℝ)
      let poly := rec.value.map GaussianRational.toComplex
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        poly.eval (contourPoint triangle.first triangle.second t) ≠ 0 ∧
          poly.eval (contourPoint triangle.second triangle.third t) ≠ 0 ∧
          poly.eval (contourPoint triangle.first triangle.third t) ≠ 0)
    (x : Fin (scaledPolynomialRecordWidth q + neffSelectionWidth q) → Bool)
    (hx : ∀ i (hi : i < scaledPolynomialRecordWidth q), x ⟨i, by omega⟩ = scaledPolynomialRecordBits
      rec ⟨i, hi⟩)
    (hzx : ∀ j (hj : j < 3 * 2 ^ q), x ⟨scaledPolynomialRecordWidth q + 1 + j, by
      unfold neffSelectionWidth; omega⟩ = gaussianFractionRecordBits z ⟨j, hj⟩)
    (hb : ∀ j (hj : j < 2 ^ q), x ⟨factorBandBase q + j, by
      unfold neffSelectionWidth factorBandBase; omega⟩ = band.testBit j)
    {cap : ℕ} (hbank : 5 * (k + 1) < 2 ^ q)
    (hdivide : fixedScaleDivisionCapacity (factorDivisionWidth q + 1) (factorDivisionWidth
      q) < 2 ^ q)
    (hwidth : newtonIntegerDeterminantBits k cap + (factorBudget d r c m).roundPrecision
      ≤ factorDivisionWidth q)
    (ha : ∀ j, (factorMoments d r c m side rec z band hd k j).Fits cap)
    (hk' : k < 2 ^ q) (hprec : (factorBudget d r c m).roundPrecision < 2 ^ q)
    (w : Fin (scaledPolynomialRecordWidth q)) :
    (factorSchedule q d k r c m side).contents x (factorSchedule q d k r c m side).depth w.val =
      scaledPolynomialRecordBits
        (factorChild (factorPolynomial d r c m side rec z band hd k) k (factorBudget d r c
          m).roundPrecision) w := by
  have hmon := factor_rationalNeffFactor_monic k
    (gaussianMomentStream (factorMoments d r c m side rec z band hd k))
  have hP : (factorPolynomial d r c m side rec z band hd k).coeff k = 1 := by
    have h1 := hmon.1.leadingCoeff
    rw [Polynomial.leadingCoeff, hmon.2] at h1
    exact h1
  refine (factor_routeInto_contents_pt
    (s := (factorMomentBank q d k r c m side).routeInto
          (factorNewtonBank q k (factorBudget d r c m).roundPrecision)
          (factorMomentGather q (factorMomentArmWidth q d r c m side)))
    (t := bitSource (scaledPolynomialRecordWidth q))
    (factorAssembly q k (factorBudget d r c m).roundPrecision
        (factorNewtonArmWidth q k (factorBudget d r c m).roundPrecision)) x
    (fun i : Fin (scaledPolynomialRecordWidth q) =>
      (factorAssembly q k (factorBudget d r c m).roundPrecision
        (factorNewtonArmWidth q k (factorBudget d r c m).roundPrecision) i.val).eval
        (((factorMomentBank q d k r c m side).routeInto
          (factorNewtonBank q k (factorBudget d r c m).roundPrecision)
          (factorMomentGather q (factorMomentArmWidth q d r c m side))).contents x
          ((factorMomentBank q d k r c m side).routeInto
          (factorNewtonBank q k (factorBudget d r c m).roundPrecision)
          (factorMomentGather q (factorMomentArmWidth q d r c m side))).depth))
    (fun _ => rfl) w.val).trans ?_
  refine (bitSource_read _ w.val w.isLt).trans ?_
  refine factorAssembly_eval _ hP hk' hprec _ ?_ w
  intro j hj bit
  rw [factor_routeInto_contents_pt (s := factorMomentBank q d k r c m side)
    (t := factorNewtonBank q k (factorBudget d r c m).roundPrecision)
    (factorMomentGather q (factorMomentArmWidth q d r c m side)) x
    (gaussianFractionRecordsBits (factorMoments d r c m side rec z band hd k))
    (fun i => congrFun (factorMomentGather_load side band hd hq hW hk rec hrec z x0 slopeValue
      hz hs hband
      hslope havoid x hx hzx hb) i)]
  exact factorNewtonBank_read hbank hdivide hwidth _ ha ⟨j, hj⟩ bit

end RelativizedClasses
