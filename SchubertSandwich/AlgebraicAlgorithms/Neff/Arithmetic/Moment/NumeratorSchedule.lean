import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.DerivativeFrame

/-! # Route the derivative words into the moment's shifted coefficient positions -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

private abbrev N (q : ℕ) := 2 ^ q
private abbrev G (q : ℕ) := gaussianCoefficientCapacity q
private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q
private abbrev Word (q : ℕ) := ZMod (2 ^ (N q))

/-- The derivative is shifted by the moment index inside each numerator plane. -/
def momentNumeratorGather (q moment wire : ℕ) : AddressedGate :=
  let width := (parallelDerivativeSchedule q 1).width
  if wire < G q then
    let plane := (decide (N q * N q ≤ wire)).toNat
    let k := wire % (N q * N q) / N q
    if moment ≤ k then .copy (plane * width + ((k - moment) * N q + wire % N q))
    else .constant false
  else .copy (2 * width + (wire - G q))

/-- The complete derivative-scaled coefficient bank has the original denominator. -/
abbrev momentNumeratorSchedule (q moment : ℕ) : LayerSchedule :=
  (momentDerivativeFrame q).routeInto (bitSource (W q)) (momentNumeratorGather q moment)

private theorem componentRecord_read {q degree : ℕ} (p : GaussianScaledPolynomial)
    (hp : p.numerator.natDegree ≤ degree) (im : Bool) (k bit : Fin (N q)) :
    scaledPolynomialRecordBits p
      ((⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt im k bit⟩ :
        Fin (G q)).castLE (Nat.le_add_right _ _)) =
    modularBit ((p.integerComponentNumerator im degree).coeff k.val : Word q) bit := by
  let j : Fin (G q) := ⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt
    im k bit⟩
  rw [scaledPolynomialRecordBits, polynomialWithDenominatorBits_numerator,
    gaussianPolynomialBits_component _ im k bit,
    coeff_map, GaussianScaledPolynomial.integerComponentNumerator_coeff hp]
  cases im
  · rw [PolynomialSystems.QuadraticComponents.component_false, gaussianWordReduction_re,
    PolynomialSystems.QuadraticComponents.component_false]
  · rw [PolynomialSystems.QuadraticComponents.component_true, gaussianWordReduction_im,
    PolynomialSystems.QuadraticComponents.component_true]

/-- The schedule computes exactly the polynomial X^moment times the given derivative. -/
theorem momentNumeratorSchedule_eval {q degree : ℕ} (hq : 1 < N q)
    (p : GaussianScaledPolynomial) (hp : p.numerator.natDegree ≤ degree)
    (hd : degree < N q) (moment : ℕ) (i : Fin (W q)) :
    (momentNumeratorSchedule q moment).circuit.eval (scaledPolynomialRecordBits p) i =
      scaledPolynomialRecordBits (p.momentNumerator moment) i := by
  let B := momentDerivativeFrame q
  let D := parallelDerivativeSchedule q 1
  let input := scaledPolynomialRecordBits (q := q) p
  let A := p.momentNumerator moment
  obtain ⟨hpoly, hden⟩ := momentDerivativeFrame_reads (q := q) hq hp hd
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (momentNumeratorGather q moment i.val).eval (B.contents input B.depth) =
    scaledPolynomialRecordBits A i
  by_cases hi : i.val < G q
  · let j : Fin (G q) := ⟨i.val,hi⟩
    obtain ⟨im, k, bit, he⟩ := exists_gaussianCoefficientAddress j
    have addr : i.val = gaussianCoefficientAddress q im k.val bit.val := he
    obtain ⟨hs, hk, hb⟩ := gaussianCoeffAddress_decode im k bit
    have hplane : (decide (N q * N q ≤ i.val)).toNat = im.toNat :=
      congrArg Bool.toNat (by rw [addr]; exact hs)
    have hslot : i.val % (N q * N q) / N q = k.val := addr ▸ hk
    have hbit : i.val % N q = bit.val := addr ▸ hb
    have eq : i = (⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt
      im k bit⟩ :
        Fin (G q)).castLE (Nat.le_add_right _ _) := Fin.ext addr
    have sourceBit := componentRecord_read A (GaussianScaledPolynomial.momentNumerator_natDegree_le
      p moment degree hp)
      im k bit
    rw [GaussianScaledPolynomial.momentNumerator_component hp, coeff_X_pow_mul'] at sourceBit
    conv_rhs => rw [eq, sourceBit]
    simp only [momentNumeratorGather, ite_eq_left hi, hplane, hslot, hbit]
    by_cases h : moment ≤ k.val
    · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval]
      let plane : Fin 2 := ⟨im.toNat, by cases im <;> decide⟩
      let degreeSlot : Fin (N q) := ⟨k.val - moment, (Nat.sub_le _ _).trans_lt k.isLt⟩
      have e : decide (plane.val = 1) = im := by cases im <;> rfl
      have out := hpoly plane degreeSlot bit
      change B.contents input B.depth (im.toNat * D.width + ((k.val - moment) * N q + bit.val)) =
        modularBit ((p.integerComponentNumerator (decide (plane.val = 1)) degree).derivative.coeff
          (k.val - moment) : Word q) bit at out
      rw [e] at out
      exact out
    · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval, Int.cast_zero]
      simp [modularBit]
  · let k : Fin (N q) := ⟨i.val - G q, by have h : i.val < G q + N q := i.isLt; omega⟩
    have e : i = ⟨G q + k.val, Nat.add_lt_add_left k.isLt _⟩ := Fin.ext (by
      change i.val = G q + (i.val-G q); omega)
    rw [momentNumeratorGather, ite_eq_right hi, AddressedGate.eval]
    conv_rhs => rw [e, scaledPolynomialRecordBits, polynomialDenominatorBits_read]
    exact hden k

/-- The extra gather uses the same derivative frames for all moment indices. -/
theorem momentNumeratorDirectory {q moment : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat moment) :
    LayerDirectory (fun x => momentNumeratorSchedule (q x) (moment x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let g := (c 2).mul (n.mul n)
  let D := parallelDerivativeDirectory hq (c 1)
  apply (momentDerivativeFrameDirectory hq).routeInto (LayerDirectory.source (g.add n))
  intro shape layer wire hs _ i
  let width := D.width.comp hs
  let w := n.comp hs
  let n2 := w.mul w
  let split := g.comp hs
  let k := (i.mod n2).div w
  let m := hm.comp hs
  let plane := DirectoryNat.branch (n2.le i) (c 1) (c 0)
  let route := DirectoryGate.branch (i.lt split)
    (.branch (m.le k) (.copy ((plane.mul width).add (((k.sub m).mul w).add (i.mod w))))
      (.constant false))
    (.copy (((c 2).mul width).add (i.sub split)))
  apply route.equal
  intro x
  by_cases h1 : wire x < 2 * (2 ^ q (shape x) * 2 ^ q (shape x))
  · by_cases h3 : moment (shape x) ≤ wire x % (2 ^ q (shape x) * 2 ^ q (shape x)) / 2 ^ q (shape x)
    · by_cases h2 : 2 ^ q (shape x) * 2 ^ q (shape x) ≤ wire x <;>
        simp [momentNumeratorGather, h1, h2, h3]
    · simp [momentNumeratorGather, h1, h3]
  · simp [momentNumeratorGather, h1]

end RelativizedClasses
