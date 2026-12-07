import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorAtRecord

/-! # Routes between dense polynomial words and scalar fraction records -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev polyWidth (q : ℕ) := gaussianCoefficientCapacity q + 2 ^ q

/-- The coefficient and the shared denominator travel together as one ordinary fraction. -/
def polynomialCoefficientRoute (q coefficient wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let i := wire % n
  let row := wire / n
  if row = 0 then .copy (coefficient * n + i)
  else if row = 1 then .copy ((n + coefficient) * n + i)
  else .copy (gaussianCoefficientCapacity q + i)

/-- Read one coefficient record from the dense polynomial representation. -/
abbrev polynomialCoefficientSchedule (q coefficient : ℕ) : LayerSchedule :=
  (bitSource (polyWidth q)).routeInto (bitSource (3 * 2 ^ q)) (polynomialCoefficientRoute q
    coefficient)

/-- The modular record represents the corresponding exact fraction with shared denominator. -/
theorem gaussianPolynomialCoefficient_bits {q : ℕ} (p : GaussianScaledPolynomial)
    (k : Fin (2 ^ q)) (i : Fin (3 * 2 ^ q)) :
    (polynomialCoefficientSchedule q k.val).circuit.eval
      (polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator) i =
      gaussianFractionRecordBits (p.readCoeff k.val) i := by
  let f := p.numerator.map (gaussianWordReduction q)
  let A := bitSource (polyWidth q)
  let input := polynomialWithDenominatorBits f p.denominator
  obtain ⟨row, bit, he⟩ := exists_block_address i
  have hi : i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext he
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    hi, gaussianFractionRecordBits_at]
  change (polynomialCoefficientRoute q k.val (row.val * 2 ^ q + bit.val)).eval (A.contents
    input 0) = _
  simp only [polynomialCoefficientRoute, block_address_div row bit, block_address_mod row bit]
  have read (im : Bool) :
      A.contents input 0 (gaussianCoefficientAddress q im k.val bit.val) =
        modularBit (PolynomialSystems.QuadraticComponents.component im (f.coeff k.val)) bit := by
    let j : Fin (gaussianCoefficientCapacity q) :=
      ⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt im k bit⟩
    exact (bitSource_contents input (j.castLE (Nat.le_add_right _ _))).trans <|
      (polynomialWithDenominatorBits_numerator _ _ j).trans (gaussianPolynomialBits_component
        f im k bit)
  by_cases r0 : row.val = 0
  · rw [ite_eq_left r0, AddressedGate.eval, r0]
    have e : gaussianCoefficientAddress q false k.val bit.val = k.val * 2 ^ q + bit.val := by
      simp [gaussianCoefficientAddress]
    rw [← e]
    change A.contents input 0 (gaussianCoefficientAddress q false k.val bit.val) =
      modularBit (↑(p.readCoeff k.val).real : Word q) bit
    rw [read false, coeff_map, PolynomialSystems.QuadraticComponents.component_false,
      gaussianWordReduction_re]
    rfl
  · rw [ite_eq_right r0]
    by_cases r1 : row.val = 1
    · rw [ite_eq_left r1, AddressedGate.eval, r1]
      have e : gaussianCoefficientAddress q true k.val bit.val = (2 ^ q + k.val) * 2 ^ q +
        bit.val := by
        simp [gaussianCoefficientAddress, Nat.add_mul, Nat.add_assoc]
      rw [← e]
      change A.contents input 0 (gaussianCoefficientAddress q true k.val bit.val) =
        modularBit (↑(p.readCoeff k.val).imag : Word q) bit
      rw [read true, coeff_map, PolynomialSystems.QuadraticComponents.component_true,
        gaussianWordReduction_im]
      rfl
    · have h : row.val = 2 := by have hh := row.isLt; omega
      rw [ite_eq_right r1, AddressedGate.eval, h]
      let j : Fin (polyWidth q) := ⟨gaussianCoefficientCapacity q + bit.val, Nat.add_lt_add_left
        bit.isLt _⟩
      change A.contents input 0 j.val = modularBit (((p.readCoeff k.val).denominator : ℤ)
        : Word q) bit
      rw [Int.cast_natCast]
      exact (bitSource_contents input j).trans (polynomialDenominatorBits_read f _ bit)

/-- Write a scalar fraction as a polynomial supported in degree zero. -/
def fractionConstantRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  if wire < G then
    if wire / n = 0 then .copy (wire % n)
    else if wire / n = n then .copy (n + wire % n)
    else .constant false
  else .copy (2 * n + (wire - G))

/-- Expand the two numerator fields into their constant polynomial slots. -/
abbrev fractionConstantSchedule (q : ℕ) : LayerSchedule :=
  (bitSource (3 * 2 ^ q)).routeInto (bitSource (polyWidth q)) (fractionConstantRoute q)

/-- The result is the ordinary dense record of the constant polynomial. -/
theorem fractionConstantSchedule_eval {q : ℕ} (x : GaussianFraction) (i : Fin (polyWidth q)) :
    let p := GaussianScaledPolynomial.constant x
    (fractionConstantSchedule q).circuit.eval (gaussianFractionRecordBits x) i =
      polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator
        i := by
  intro p
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let f := p.numerator.map (gaussianWordReduction q)
  let src := gaussianFractionRecordBits (q := q) x
  have hn := Nat.two_pow_pos q
  have read (row : Fin 3) (bit : Fin n) :
      (bitSource (3 * n)).contents src 0 (row.val * n + bit.val) =
        modularBit (gaussianFractionInputWord x (GaussianFraction.ofInt 0 0) row.val : Word
          q) bit := by
    let j : Fin (3*n) := ⟨row.val * n + bit.val, block_address_lt row bit⟩
    exact (bitSource_contents src j).trans (gaussianFractionRecordBits_at x row bit)
  have run : (fractionConstantSchedule q).circuit.eval src i =
      (fractionConstantRoute q i.val).eval ((bitSource (3 * n)).contents src 0) := by
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  rw [run]
  by_cases h : i.val < G
  · let j : Fin G := ⟨i.val, h⟩
    obtain ⟨im, k, bit, hj⟩ := exists_gaussianCoefficientAddress j
    have e : i = (⟨gaussianCoefficientAddress q im k.val bit.val, gaussianCoefficientAddress_lt
      im k bit⟩ :
        Fin G).castLE (Nat.le_add_right _ _) := Fin.ext hj
    rw [e, polynomialWithDenominatorBits_numerator, gaussianPolynomialBits_component]
    have hk := k.isLt
    let row : Fin (2 * n) := ⟨im.toNat * n + k.val, by
      cases im <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul,
        Nat.zero_add] <;> omega⟩
    have ea : gaussianCoefficientAddress q im k.val bit.val = row.val * n + bit.val := by
      simp only [gaussianCoefficientAddress, row, n, Nat.add_mul, Nat.mul_assoc]
      ring
    have haddr := gaussianCoefficientAddress_lt im k bit
    change (fractionConstantRoute q (gaussianCoefficientAddress q im k.val bit.val)).eval
      ((bitSource (3 * n)).contents src 0) = modularBit
        (PolynomialSystems.QuadraticComponents.component im (f.coeff k.val)) bit
    unfold fractionConstantRoute
    rw [ite_eq_left haddr, ea, block_address_div row bit, block_address_mod row bit]
    have hf : f.coeff k.val = if k.val = 0 then ⟨(x.real : Word q), (x.imag : Word q)⟩ else 0 := by
      simp only [f, p, GaussianScaledPolynomial.constant, Polynomial.map_C, coeff_C]
      split
      · apply QuadraticAlgebra.ext
        · exact gaussianWordReduction_re q _
        · exact gaussianWordReduction_im q _
      · rfl
    rw [hf]
    by_cases he : k.val = 0
    · rw [ite_eq_left he]
      cases im
      · have er : row.val = 0 := by change 0 * n + k.val = 0; rw [zero_mul, zero_add, he]
        rw [ite_eq_left er, AddressedGate.eval,
          PolynomialSystems.QuadraticComponents.component_false]
        simpa only [Fin.val_zero, zero_mul, zero_add, gaussianFractionInputWord] using read 0 bit
      · have er : row.val = n := by change 1 * n + k.val = n; omega
        rw [ite_eq_right (by omega : row.val ≠ 0), ite_eq_left er, AddressedGate.eval,
          PolynomialSystems.QuadraticComponents.component_true]
        simpa only [Fin.val_one, one_mul, gaussianFractionInputWord] using read 1 bit
    · rw [ite_eq_right he]
      have er₀ : row.val ≠ 0 := by change im.toNat * n + k.val ≠ 0; omega
      have er₁ : row.val ≠ n := by
        change im.toNat * n + k.val ≠ n
        cases im <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul,
          Nat.zero_add] <;> omega
      rw [ite_eq_right er₀, ite_eq_right er₁, AddressedGate.eval]
      cases im <;> simp [PolynomialSystems.QuadraticComponents.component, modularBit]

  · let j : Fin n := ⟨i.val - G, by have h' : i.val < G + n := i.isLt; omega⟩
    have e : i = ⟨G + j.val, Nat.add_lt_add_left j.isLt G⟩ := Fin.ext (by
      change i.val = G + (i.val - G); omega)
    rw [e, polynomialDenominatorBits_read]
    have hcopy : fractionConstantRoute q (G + j.val) = .copy (2 * n + j.val) := by
      unfold fractionConstantRoute
      rw [ite_eq_right (by omega : ¬ G + j.val < G), Nat.add_sub_cancel_left]
    rw [hcopy, AddressedGate.eval]
    have hread := read (2 : Fin 3) j
    simp only [show (2 : Fin 3).val = 2 from rfl, gaussianFractionInputWord,
      Int.cast_natCast] at hread
    exact hread

/-- All coordinates have compact three-way address descriptors. -/
theorem polynomialCoefficientDirectory {q coefficient : List Bool → ℕ}
    (hq : UnaryFn q) (hk : DirectoryNat coefficient) :
    LayerDirectory (fun x => polynomialCoefficientSchedule (q x) (coefficient x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let G := (c 2).mul (n.mul n)
  let W := G.add n
  apply (LayerDirectory.source W).routeInto (LayerDirectory.source ((c 3).mul n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let i := hw.mod w
  let j := hw.div w
  let k := hk.comp hs
  exact .branch (j.eq (c 0)) (.copy ((k.mul w).add i))
    (.branch (j.eq (c 1)) (.copy (((w.add k).mul w).add i)) (.copy ((G.comp hs).add i)))

/-- The zero padding fills all coefficients beyond the constant slot. -/
theorem fractionConstantDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => fractionConstantSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let G := (c 2).mul (n.mul n)
  apply (LayerDirectory.source ((c 3).mul n)).routeInto (LayerDirectory.source (G.add n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let H := G.comp hs
  let k := hw.div w
  let i := hw.mod w
  exact .branch (hw.lt H)
    (.branch (k.eq (c 0)) (.copy i) (.branch (k.eq w) (.copy (w.add i)) (DirectoryGate.constant
      false)))
    (.copy (((c 2).mul w).add (hw.sub H)))

end RelativizedClasses