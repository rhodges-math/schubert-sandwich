import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HomogeneousCompose

/-! # Compact homogeneous composition from two polynomial records -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The outer and inner polynomial use the usual dense coefficient and denominator record. -/
noncomputable def homogeneousComposeInputs {q : ℕ} (p a : GaussianScaledPolynomial) :
    Fin (2 * (gaussianCoefficientCapacity q + 2 ^ q)) → Bool :=
  carryInputs
    (polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator)
    (polynomialWithDenominatorBits (a.numerator.map (gaussianWordReduction q)) a.denominator)

/-- Load the inner numerator, its scalar denominator base, and the outer numerator in that order. -/
def homogeneousComposeLoad (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let W := G + n
  let j := wire / G
  let b := wire % G
  if wire < 3 * G then
    if j = 0 then .copy (W + b)
    else if j = 1 then
      if b < n then .copy (W + (G + b)) else .constant false
    else .copy b
  else
    let k := wire - 3 * G
    if k < n then .copy (G + k) else .copy (W + (G + (k - n)))

/-- The homogeneous composition uses the same finite weighted powers as the Taylor shift. -/
abbrev homogeneousComposeSchedule (q degree : ℕ) : LayerSchedule :=
  (bitSource (2 * (gaussianCoefficientCapacity q + 2 ^ q))).routeInto
    (weightedRationalPower q degree) (homogeneousComposeLoad q)

/-- Compiled access to both coefficient records uses bounded quotient and remainder addresses. -/
theorem homogeneousComposeDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat
    degree) :
    LayerDirectory (fun x => homogeneousComposeSchedule (q x) (degree x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let G := (c 2).mul (n.mul n)
  let W := G.add n
  let T := (c 3).mul G
  apply (LayerDirectory.source ((c 2).mul W)).routeInto (weightedRationalPowerDirectory hq hd)
  intro shape layer wire hs _ hw
  let g := G.comp hs
  let w := W.comp hs
  let N := n.comp hs
  let t := T.comp hs
  let j := hw.div g
  let b := hw.mod g
  let k := hw.sub t
  exact .branch (hw.lt t)
    (.branch (j.eq (c 0)) (.copy (w.add b))
      (.branch (j.eq (c 1)) (.branch (b.lt N) (.copy (w.add (g.add b))) (DirectoryGate.constant
        false))
        (.copy b)))
    (.branch (k.lt N) (.copy (g.add k)) (.copy (w.add (g.add (k.sub N)))))

private theorem homogeneousComposeLoad_correct {q degree : ℕ} (p a : GaussianScaledPolynomial) :
    let A := a.numerator.map (gaussianWordReduction q)
    let P := p.numerator.map (gaussianWordReduction q)
    let G := gaussianCoefficientCapacity q
    let W := G + 2 ^ q
    (fun i : Fin (weightedRationalPower q degree).literalCount =>
      (homogeneousComposeLoad q i.val).eval ((bitSource (2 * W)).contents (homogeneousComposeInputs
        p a) 0)) =
      weightedRationalPowerInputs A P p.denominator a.denominator := by
  intro A P G W
  let n := 2 ^ q
  let d := a.denominator
  let D := taylorDenominatorBasis (d : Word q)
  let L := polynomialWithDenominatorBits P p.denominator
  let R := polynomialWithDenominatorBits A d
  let T := taylorPowerSource q
  let seed := homogeneousComposeInputs (q := q) p a
  let read := (bitSource (2 * W)).contents seed 0
  have readOuter (j : Fin W) : read j.val = L j := bitSource_carryInputs_first L R j
  have readInner (j : Fin W) : read (W + j.val) = R j := bitSource_carryInputs_second L R j
  have readDenominator (b : Fin G) :
      (if b.val < n then AddressedGate.copy (W + (G + b.val)) else .constant false).eval read =
        gaussianPolynomialBits D b := by
    have hInput : gaussianPolynomialBits D b =
        if h : b.val < n then modularBit (d : Word q) ⟨b.val, h⟩ else false := by
      obtain ⟨im, j, bit, he⟩ := exists_gaussianCoefficientAddress b
      have hb : b = ⟨gaussianCoefficientAddress q im j.val bit.val, gaussianCoefficientAddress_lt
        im j bit⟩ :=
        Fin.ext he
      rw [hb, gaussianPolynomialBits_component]
      dsimp only [D, taylorDenominatorBasis]
      rw [coeff_C]
      cases im
      · by_cases hj : j.val = 0
        · have h : gaussianCoefficientAddress q false j.val bit.val = bit.val := by
            simp [gaussianCoefficientAddress, hj]
          have hlt : gaussianCoefficientAddress q false j.val bit.val < n := by
            rw [h]; exact bit.isLt
          rw [dite_eq_left hlt, ite_eq_left hj,
            PolynomialSystems.QuadraticComponents.component_false, QuadraticAlgebra.algebraMap_re]
          exact congrArg (modularBit (d : Word q)) (Fin.ext h.symm)
        · have h : ¬ gaussianCoefficientAddress q false j.val bit.val < n := by
            have hn : n ≤ j.val * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)
            unfold gaussianCoefficientAddress
            simp only [Bool.toNat_false, zero_mul, zero_add]
            exact not_lt.mpr (hn.trans (Nat.le_add_right _ _))
          simp [hj, h, PolynomialSystems.QuadraticComponents.component, modularBit]
      · have hn : n ≤ n*n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q)
        have h : ¬ gaussianCoefficientAddress q true j.val bit.val < n := by
          unfold gaussianCoefficientAddress
          simp only [Bool.toNat_true, one_mul]
          exact not_lt.mpr (hn.trans (Nat.le_add_right _ _))
        rw [dite_eq_right h]
        by_cases hj : j.val = 0 <;> simp [hj, PolynomialSystems.QuadraticComponents.component,
          modularBit]
    rw [hInput]
    by_cases h : b.val < n
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval,
        readInner ⟨G + b.val, Nat.add_lt_add_left h G⟩]
      exact polynomialDenominatorBits_read A d ⟨b.val, h⟩
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
  funext i
  have ht : i.val < 3 * G + 2 * n := i.isLt
  change (homogeneousComposeLoad q i.val).eval read =
    if h : i.val < 3 * G then T.contents (taylorPowerInputs A D P) 0 i.val
    else carryInputs (modularBit (p.denominator : Word q)) (modularBit (d : Word q))
      ⟨i.val - 3 * G, by omega⟩
  by_cases h : i.val < 3 * G
  · let site : Fin (3 * G) := ⟨i.val, h⟩
    obtain ⟨j, b, he⟩ := exists_block_address site
    have hdiv : i.val / G = j.val := he ▸ block_address_div j b
    have hmod : i.val % G = b.val := he ▸ block_address_mod j b
    dsimp only [homogeneousComposeLoad]
    rw [ite_eq_left h, dite_eq_left h, hdiv, hmod, ← show site.val = i.val from rfl, he,
      taylorPowerSource_read]
    fin_cases j
    · change read (W + b.val) = gaussianPolynomialBits A b
      exact (readInner (b.castLE (Nat.le_add_right _ _))).trans
        (polynomialWithDenominatorBits_numerator _ _ b)
    · exact readDenominator b
    · change read b.val = gaussianPolynomialBits P b
      exact (readOuter (b.castLE (Nat.le_add_right _ _))).trans
        (polynomialWithDenominatorBits_numerator _ _ b)
  · dsimp only [homogeneousComposeLoad]
    rw [ite_eq_right h, dite_eq_right h, carryInputs]
    let j := i.val - 3 * G
    by_cases hj : j < n
    · rw [ite_eq_left hj, dite_eq_left hj, AddressedGate.eval,
        readOuter ⟨G + j, Nat.add_lt_add_left hj G⟩]
      exact polynomialDenominatorBits_read P p.denominator ⟨j, hj⟩
    · have hbit : j - n < n := by omega
      rw [ite_eq_right hj, dite_eq_right hj, AddressedGate.eval,
        readInner ⟨G + (j - n), Nat.add_lt_add_left hbit G⟩]
      exact polynomialDenominatorBits_read A d ⟨j-n, hbit⟩

/-- Every output bit agrees with the exact unreduced homogeneous composition. -/
theorem homogeneousComposeSchedule_eval {q degree : ℕ}
    (hq : 2 ≤ q) (hd : degree < taylorBankHalf q) (p a : GaussianScaledPolynomial)
    (ha : degree * a.numerator.natDegree < taylorBankHalf q)
    (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    let T := p.homogeneousCompose a degree
    (homogeneousComposeSchedule q degree).circuit.eval (homogeneousComposeInputs p a) i =
      polynomialWithDenominatorBits (T.numerator.map (gaussianWordReduction q)) T.denominator
        i := by
  intro T
  have hT : (T.numerator.map (gaussianWordReduction q)).natDegree < taylorBankHalf q :=
    (natDegree_map_le.trans (GaussianScaledPolynomial.homogeneousCompose_natDegree_le p a
      degree)).trans_lt ha
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    homogeneousComposeLoad_correct,
    ← LayerSchedule.eval_eq_contents, weightedRationalPower_eval hq hd _ _ _ _
      (by rw [homogeneousCompose_mod]; exact hT), homogeneousCompose_mod]
  have hden : T.denominator = p.denominator * a.denominator ^ degree := rfl
  rw [hden, Nat.cast_mul, Nat.cast_pow]

end RelativizedClasses
