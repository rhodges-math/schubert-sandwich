import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HomogeneousCompose
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory

/-! # Shared-denominator affine data for each contour side -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial
open scoped Polynomial

/-- Each of the two coefficients is scaled by the other fraction's denominator. -/
theorem affinePolynomial_numerator_coeff (left direction : GaussianFraction) (k : ℕ) :
    (affinePolynomial left direction).numerator.coeff k =
      if k = 0 then
        ⟨left.real * direction.denominator, left.imag * direction.denominator⟩
      else if k = 1 then
        ⟨direction.real * left.denominator, direction.imag * left.denominator⟩
      else 0 := by
  have eq (z : GaussianNumerator) (c : ℕ) : (c : GaussianNumerator) * z =
      ⟨z.re * c, z.im * c⟩ := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, mul_comm]
  dsimp only [affinePolynomial, add, constant, mul]
  rw [Nat.mul_one, ← C_mul, ← mul_assoc, ← C_mul, eq, eq, coeff_add, coeff_C, coeff_C_mul, coeff_X]
  by_cases h : k = 0
  · subst k
    simp
  · by_cases h₁ : k = 1
    · subst k
      simp
    · simp [h, h₁, Ne.symm h₁]

/-- Every affine side admits the same degree-one allocation. -/
theorem affinePolynomial_degree_le (left direction : GaussianFraction) :
    (affinePolynomial left direction).numerator.natDegree ≤ 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  rw [affinePolynomial_numerator_coeff, ite_eq_right (by omega), ite_eq_right hk.ne']

/-- The common denominator is the product of the two given denominators. -/
theorem affinePolynomial_denominator (left direction : GaussianFraction) :
    (affinePolynomial left direction).denominator = left.denominator * direction.denominator := by
  simp only [affinePolynomial, add, constant, mul, Nat.mul_one]

end PolynomialSystems.GaussianScaledPolynomial

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The real and imaginary coefficients use their matched denominators. -/
def affineWordSlots (row : ℕ) : ℕ × ℕ :=
  if row = 0 then (0, 5)
  else if row = 1 then (1, 5)
  else if row = 2 then (3, 2)
  else if row = 3 then (4, 2)
  else (2, 5)

/-- Load each of the five relevant products from two standard fraction records. -/
def affineWordOperand (q row term factor bit : ℕ) : AddressedGate :=
  if term = 0 then
    if factor = 0 then .copy ((affineWordSlots row).1 * 2 ^ q + bit)
    else if factor = 1 then .copy ((affineWordSlots row).2 * 2 ^ q + bit)
    else .constant (decide (bit = 0))
  else if factor = 0 then .constant false else .constant (decide (bit = 0))

/-- The five scaled words are independent rows of the same tensor. -/
abbrev affineWordTensor (q : ℕ) : LayerSchedule :=
  wordProductSums (gaussianFractionSource q) q (wordProductFactorRoute q (affineWordOperand q))

private def affineWordFactor {q : ℕ} (left direction : GaussianFraction) (row term factor
    : ℕ) : Word q :=
  if term = 0 then
    if factor = 0 then gaussianFractionInputWord left direction (affineWordSlots row).1
    else if factor = 1 then gaussianFractionInputWord left direction (affineWordSlots row).2
    else 1
  else if factor = 0 then 0 else 1

private theorem affineWordOperand_read {q : ℕ} (left direction : GaussianFraction)
    (row term factor bit : Fin (2 ^ q)) :
    (affineWordOperand q row.val term.val factor.val bit.val).eval
      ((gaussianFractionSource q).contents (gaussianFractionInputs left direction) 0) =
      modularBit (affineWordFactor (q := q) left direction row.val term.val factor.val) bit := by
  unfold affineWordOperand affineWordFactor
  by_cases h : term.val = 0
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hk : factor.val = 0
    · rw [ite_eq_left hk, ite_eq_left hk, AddressedGate.eval]
      exact gaussianFractionSource_read left direction (affineWordSlots row.val).1 bit
    · rw [ite_eq_right hk, ite_eq_right hk]
      by_cases hl : factor.val = 1
      · rw [ite_eq_left hl, ite_eq_left hl, AddressedGate.eval]
        exact gaussianFractionSource_read left direction (affineWordSlots row.val).2 bit
      · rw [ite_eq_right hl, ite_eq_right hl, AddressedGate.eval, modularBit_one]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases hk : factor.val = 0
    · simp [hk, AddressedGate.eval, modularBit]
    · rw [ite_eq_right hk, ite_eq_right hk, AddressedGate.eval, modularBit_one]

private theorem affineWordFactor_product {q : ℕ} (hq : 2 ≤ 2 ^ q) (a b : GaussianFraction)
    (row term : Fin (2 ^ q)) :
    (∏ i ∈ Finset.range (2 ^ q), affineWordFactor (q := q) a b row.val term.val i) =
      if term.val = 0 then
        (gaussianFractionInputWord a b (affineWordSlots row.val).1 : Word q) *
          (gaussianFractionInputWord a b (affineWordSlots row.val).2 : Word q) else 0 := by
  by_cases ht : term.val = 0
  · rw [ite_eq_left ht]
    calc
      _ = ∏ i ∈ Finset.range 2, affineWordFactor (q := q) a b row.val term.val i := by
        symm
        apply Finset.prod_subset (Finset.range_mono hq)
        intro i _ hi
        have h : 2 ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
        simp [affineWordFactor, ht, show i ≠ 0 by omega, show i ≠ 1 by omega]
      _ = _ := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        simp [affineWordFactor, ht]
  · rw [ite_eq_right ht]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.two_pow_pos q))
      (by simp only [affineWordFactor, ite_eq_right ht, ite_true])

/-- The affine tensor emits the corresponding scaled product at every active row. -/
theorem affineWordTensor_read {q : ℕ} (hq : 2 ≤ 2 ^ q) (left direction : GaussianFraction)
    (row bit : Fin (2 ^ q)) :
    let S := affineWordTensor q
    S.contents (gaussianFractionInputs left direction) S.depth (row.val * (wordSumSchedule
      q).width + bit.val) =
      modularBit ((gaussianFractionInputWord left direction (affineWordSlots row.val).1 : Word q) *
        (gaussianFractionInputWord left direction (affineWordSlots row.val).2 : Word q)) bit := by
  intro S
  rw [wordProductSums_routedContents (source := gaussianFractionSource q) (factor :=
    affineWordOperand q)
    (gaussianFractionInputs left direction) (affineWordFactor left direction)
      (affineWordOperand_read left direction)]
  congr 1
  simp_rw [affineWordFactor_product hq]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ q))]
  · rfl
  · intro i _ hi
    exact ite_eq_right (fun e => hi (Fin.ext e))
  · simp

/-- Write the two coefficient words and fill every higher-degree slot with zero. -/
def affineWordGather (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let W := (wordSumSchedule q).width
  if wire < G then
    let slot := wire / n
    let k := slot % n
    let im := if n ≤ slot then 1 else 0
    if k ≤ 1 then .copy ((2 * k + im) * W + wire % n) else .constant false
  else .copy (4 * W + (wire - G))

/-- The usual polynomial record stores both affine numerator planes and their denominator. -/
abbrev affinePolynomialSchedule (q : ℕ) : LayerSchedule :=
  (affineWordTensor q).routeInto (bitSource (gaussianCoefficientCapacity q + 2 ^ q))
    (affineWordGather q)

/-- The affine polynomial input records give the exact polynomial coefficients and denominator. -/
theorem affinePolynomialSchedule_eval {q : ℕ} (hq : 5 ≤ 2 ^ q)
    (left direction : GaussianFraction) (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    let p := GaussianScaledPolynomial.affinePolynomial left direction
    (affinePolynomialSchedule q).circuit.eval
      (binaryBitInputs (gaussianFractionLiteralCount q .mul) (gaussianFractionRecordBits left)
        (gaussianFractionRecordBits direction)) i =
      polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator
        i := by
  intro p
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let A := affineWordTensor q
  let input := gaussianFractionInputs (q := q) left direction
  let P := p.numerator.map (gaussianWordReduction q)
  have htwo : 2 ≤ n := by omega
  have hN := Nat.two_pow_pos q
  rw [gaussianFractionPairInputs, LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    bitSource_contents]
  change (affineWordGather q i.val).eval (A.contents input A.depth) =
    polynomialWithDenominatorBits P p.denominator i
  by_cases h : i.val < G
  · let j : Fin G := ⟨i.val, h⟩
    obtain ⟨im, k, bit, he⟩ := exists_gaussianCoefficientAddress j
    let row : Fin (2 * n) := ⟨im.toNat * n + k.val, by
      have hk := k.isLt
      cases im <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, zero_add,
        one_mul] <;> omega⟩
    have ea : i.val = row.val * n + bit.val := by
      change j.val = _
      rw [he]
      dsimp only [gaussianCoefficientAddress, row, n]
      ring
    have hd : i.val / n = row.val := ea ▸ block_address_div row bit
    have hm : i.val % n = bit.val := ea ▸ block_address_mod row bit
    have hmod : row.val % n = k.val := by
      change (im.toNat * n + k.val) % n = _
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    have hbit : (if n ≤ row.val then (1 : ℕ) else 0) = im.toNat := by
      cases im
      · change (if n ≤ 0 * n + k.val then (1 : ℕ) else 0) = 0
        rw [zero_mul, zero_add, ite_eq_right (not_le.mpr k.isLt)]
      · change (if n ≤ 1 * n + k.val then (1 : ℕ) else 0) = 1
        rw [one_mul, ite_eq_left (Nat.le_add_right _ _)]
    simp only [affineWordGather, ite_eq_left h, ← show n = 2 ^ q from rfl, ← show G
      = gaussianCoefficientCapacity q from rfl, hd, hm, hmod, hbit]
    have ei : i = (⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt
      im k bit⟩ :
      Fin G).castLE (Nat.le_add_right _ _) := Fin.ext he
    have e := polynomialWithDenominatorBits_numerator P (p.denominator : Word q)
      (⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt im k
        bit⟩ : Fin G)
    rw [ei, e, gaussianPolynomialBits_component P im k bit, coeff_map,
      GaussianScaledPolynomial.affinePolynomial_numerator_coeff]
    by_cases h₀ : k.val = 0
    · rw [ite_eq_left (by omega : k.val ≤ 1), ite_eq_left h₀, AddressedGate.eval, h₀]
      cases im
      · have out := affineWordTensor_read htwo left direction ⟨0, hN⟩ bit
        rw [PolynomialSystems.QuadraticComponents.component_false, gaussianWordReduction_re,
          Int.cast_mul]
        exact out
      · have out := affineWordTensor_read htwo left direction ⟨1, by omega⟩ bit
        rw [PolynomialSystems.QuadraticComponents.component_true, gaussianWordReduction_im,
          Int.cast_mul]
        exact out
    · rw [ite_eq_right h₀]
      by_cases h₁ : k.val = 1
      · rw [ite_eq_left (by omega : k.val ≤ 1), ite_eq_left h₁, AddressedGate.eval, h₁]
        cases im
        · have out := affineWordTensor_read htwo left direction ⟨2, by omega⟩ bit
          rw [PolynomialSystems.QuadraticComponents.component_false, gaussianWordReduction_re,
            Int.cast_mul]
          exact out
        · have out := affineWordTensor_read htwo left direction ⟨3, by omega⟩ bit
          rw [PolynomialSystems.QuadraticComponents.component_true, gaussianWordReduction_im,
            Int.cast_mul]
          exact out
      · rw [ite_eq_right (by omega : ¬ k.val ≤ 1), ite_eq_right h₁, AddressedGate.eval, map_zero]
        cases im <;> simp [PolynomialSystems.QuadraticComponents.component, modularBit]
  · let j : Fin n := ⟨i.val - G, by have hi : i.val < G + n := i.isLt; omega⟩
    have e : i = ⟨G + j.val, Nat.add_lt_add_left j.isLt G⟩ := Fin.ext (by
      change i.val = G + (i.val-G); omega)
    rw [affineWordGather, ite_eq_right h, AddressedGate.eval, e, polynomialDenominatorBits_read,
      GaussianScaledPolynomial.affinePolynomial_denominator, Nat.cast_mul]
    have out := affineWordTensor_read htwo left direction ⟨4, hq⟩ j
    change A.contents input A.depth (4 * (wordSumSchedule q).width + j.val) =
      modularBit (((left.denominator : ℤ) : Word q) * ((direction.denominator : ℤ) : Word
        q)) j at out
    rw [Int.cast_natCast, Int.cast_natCast] at out
    change A.contents input A.depth (4 * (wordSumSchedule q).width + (G + j.val - G)) = _
    rw [Nat.add_sub_cancel_left]
    exact out

/-- Word products and degree-one gathering use only fixed address tests. -/
theorem affinePolynomialDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => affinePolynomialSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let W := (wordSumDirectory hq).width
  let G := (c 2).mul (n.mul n)
  have H : LayerDirectory (fun x => affineWordTensor (q x)) := by
    apply wordProductSumsDirectory (LayerDirectory.source ((c 6).mul n)) hq
    apply wordProductFactorDirectory hq
    intro shape row term factor bit hs hr ht hf hb
    let w := n.comp hs
    let a := DirectoryNat.branch (hr.eq (c 0)) (c 0)
      (DirectoryNat.branch (hr.eq (c 1)) (c 1)
        (DirectoryNat.branch (hr.eq (c 2)) (c 3) (DirectoryNat.branch (hr.eq (c 3)) (c 4) (c 2))))
    let b := DirectoryNat.branch (hr.eq (c 0)) (c 5)
      (DirectoryNat.branch (hr.eq (c 1)) (c 5)
        (DirectoryNat.branch (hr.eq (c 2)) (c 2) (DirectoryNat.branch (hr.eq (c 3)) (c 2) (c 5))))
    have a' : DirectoryNat (fun x => (affineWordSlots (row x)).1) := by
      apply a.congr
      intro x
      unfold affineWordSlots
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> rfl
    have b' : DirectoryNat (fun x => (affineWordSlots (row x)).2) := by
      apply b.congr
      intro x
      unfold affineWordSlots
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> rfl
    let one := DirectoryGate.test (hb.eq (c 0))
    let zero := DirectoryGate.constant false
    exact .branch (ht.eq (c 0)) (.branch (hf.eq (c 0)) (.copy ((a'.mul w).add hb))
      (.branch (hf.eq (c 1)) (.copy ((b'.mul w).add hb)) one)) (.branch (hf.eq (c 0)) zero one)
  apply H.routeInto (LayerDirectory.source (G.add n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let g := G.comp hs
  let W' := W.comp hs
  let slot := hw.div w
  let k := slot.mod w
  let im := DirectoryNat.branch (w.le slot) (c 1) (c 0)
  exact .branch (hw.lt g)
    (.branch (k.le (c 1)) (.copy (((((c 2).mul k).add im).mul W').add (hw.mod w)))
      (DirectoryGate.constant false))
    (.copy (((c 4).mul W').add (hw.sub g)))

end RelativizedClasses