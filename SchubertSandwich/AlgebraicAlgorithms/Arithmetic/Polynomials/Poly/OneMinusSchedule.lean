import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.FractionPanel
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.WithDenominator
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs

/-! # Reverse the numerator and add the common denominator to its constant term -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial
open scoped Polynomial

/-- The jet correction 1 − B uses the intact denominator of B. -/
theorem one_add_neg_eq (p : GaussianScaledPolynomial) :
    (constant (GaussianFraction.ofInt 1 0)).add p.neg =
      ⟨C (p.denominator : GaussianNumerator) - p.numerator, p.denominator, p.denominator_pos⟩ := by
  have h : (⟨(1 : ℤ), (0 : ℤ)⟩ : GaussianNumerator) = 1 := by rfl
  simp [constant, GaussianFraction.ofInt, add, neg, h, sub_eq_add_neg]

end PolynomialSystems.GaussianScaledPolynomial

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private abbrev correctionBank (q : ℕ) : LayerSchedule :=
  (wordSubtractSchedule q).replicate (2 * 2 ^ q)

/-- Feed row zero the denominator word and every later row a zero word. -/
def polynomialOneMinusOperand (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let S := wordSubtractSchedule q
  let row := wire / S.width
  let k := wire % S.width
  if k < n then
    if row = 0 then .copy (G + k) else .constant false
  else if k < 2 * n then .copy (row * n + (k - n)) else .constant false

/-- Keep the common denominator alongside the coefficient subtraction bank. -/
abbrev polynomialOneMinusFrame (q : ℕ) : LayerSchedule :=
  let G := gaussianCoefficientCapacity q
  let n := 2 ^ q
  let B := correctionBank q
  (bitSource (G + n)).routeInto (B.carryAlong n)
    (B.carryRoute (polynomialOneMinusOperand q) (fun j => .copy (G + j)))

/-- Reassemble the standard polynomial numerator and denominator layout. -/
def polynomialOneMinusGather (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  if wire < G then .copy (wire / n * (wordSubtractSchedule q).width + wire % n)
  else .copy ((correctionBank q).width + (wire - G))

/-- The correction reuses the checked modular word subtractor in every coordinate. -/
abbrev polynomialOneMinusSchedule (q : ℕ) : LayerSchedule :=
  (polynomialOneMinusFrame q).routeInto
    (bitSource (gaussianCoefficientCapacity q + 2 ^ q)) (polynomialOneMinusGather q)

private theorem polynomialOneMinusFrame_read {q : ℕ} (p : GaussianModPolynomial q) (d : Word q) :
    let n := 2 ^ q
      let S := wordSubtractSchedule q
    let B := correctionBank q
    let T := polynomialOneMinusFrame q
    let input := polynomialWithDenominatorBits p d
    (∀ (row : Fin (2 * n)) (bit : Fin n),
      T.contents input T.depth (row.val * S.width + bit.val) =
      modularBit ((if row.val = 0 then d else 0) -
        PolynomialSystems.QuadraticComponents.component (decide (n ≤ row.val)) (p.coeff
          (row.val % n))) bit) ∧
    ∀ bit : Fin n, T.contents input T.depth (B.width + bit.val) = modularBit d bit := by
  intro n S B T input
  let G := gaussianCoefficientCapacity q
  let A := bitSource (G+n)
  let left (row : Fin (2*n)) : Word q := if row.val = 0 then d else 0
  let right (row : Fin (2*n)) : Word q :=
    PolynomialSystems.QuadraticComponents.component (decide (n ≤ row.val)) (p.coeff (row.val % n))
  let args := fun row => carryInputs (modularBit (left row)) (modularBit (right row))
  have hnum (row : Fin (2*n)) (bit : Fin n) :
      A.contents input 0 (row.val*n + bit.val) = modularBit (right row) bit := by
    let im := decide (n ≤ row.val)
    let j : Fin n := ⟨row.val % n, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
    let a : Fin G := ⟨gaussianCoefficientAddress q im j.val bit.val, gaussianCoefficientAddress_lt
      im j bit⟩
    have he : row.val*n + bit.val = a.val := by
      have hr : row.val = im.toNat * n + j.val := by
        by_cases h : row.val < n
        · simp [im, j, not_le.mpr h, Nat.mod_eq_of_lt h]
        · have hn := Nat.le_of_not_gt h
          have e : row.val / n = 1 := by
            apply Nat.le_antisymm
            · apply Nat.le_of_lt_succ
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr
              exact row.isLt
            · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos q)).mpr (by
                simpa only [one_mul] using hn)
          have ed := Nat.div_add_mod row.val n
          rw [e, Nat.mul_one] at ed
          simpa [im, j, hn] using ed.symm
      rw [hr]
      change (im.toNat*n + j.val)*n + bit.val = gaussianCoefficientAddress q im j.val bit.val
      unfold gaussianCoefficientAddress
      ring
    have h := polynomialWithDenominatorBits_numerator p d a
    change input (a.castLE (Nat.le_add_right _ _)) = gaussianPolynomialBits p a at h
    have hr := gaussianPolynomialBits_component p im j bit
    change gaussianPolynomialBits p a = modularBit (right row) bit at hr
    have hh := bitSource_contents input (a.castLE (Nat.le_add_right _ _))
    exact he.symm ▸ (hh.trans (h.trans hr))
  have hden (bit : Fin n) : A.contents input 0 (G + bit.val) = modularBit d bit :=
    (bitSource_contents input ⟨G + bit.val, Nat.add_lt_add_left bit.isLt G⟩).trans
      (polynomialDenominatorBits_read p d bit)
  have hload : (fun i : Fin B.literalCount =>
      (polynomialOneMinusOperand q i.val).eval (A.contents input 0)) = S.packBlocks args := by
    funext i
    obtain ⟨row, bit, he⟩ := exists_block_address (show Fin (2*n*S.width) from i)
    have hd : i.val / S.width = row.val := he ▸ block_address_div row bit
    have hm : i.val % S.width = bit.val := he ▸ block_address_mod row bit
    have hi : i = ⟨row.val * S.width + bit.val, block_address_lt row bit⟩ := Fin.ext he
    have hargs : S.packBlocks args i = if h : bit.val < 2*n then args row ⟨bit.val,
      h⟩ else false := by
      rw [hi]
      simp only [LayerSchedule.packBlocks, block_address_div row bit, block_address_mod row bit]
      rfl
    change AddressedGate.eval (A.contents input 0)
      (if i.val % S.width < n then
        if i.val / S.width = 0 then .copy (G + i.val % S.width) else .constant false
       else if i.val % S.width < 2*n then .copy (i.val / S.width * n + (i.val % S.width - n))
       else .constant false) = _
    rw [hd, hm, hargs]
    by_cases h : bit.val < n
    · have hh : bit.val < 2*n := by omega
      rw [ite_eq_left h, dite_eq_left hh]
      simp only [args, carryInputs]
      rw [dite_eq_left (show bit.val < 2 ^ q from h)]
      dsimp only [left]
      by_cases hr : row.val = 0
      · rw [ite_eq_left hr, AddressedGate.eval, ite_eq_left hr]
        exact hden ⟨bit.val, h⟩
      · rw [ite_eq_right hr, AddressedGate.eval, ite_eq_right hr]
        simp [modularBit]
    · rw [ite_eq_right h]
      by_cases hh : bit.val < 2*n
      · rw [ite_eq_left hh, dite_eq_left hh, AddressedGate.eval]
        simp only [args, carryInputs]
        rw [dite_eq_right (show ¬ bit.val < 2 ^ q from h)]
        exact hnum row ⟨bit.val - n, by omega⟩
      · rw [ite_eq_right hh, dite_eq_right hh, AddressedGate.eval]
  have run := A.routeCarryAlong_contents B n (polynomialOneMinusOperand q)
    (fun j => .copy (G + j)) input
  change T.contents input T.depth = _ at run
  rw [run, hload]
  constructor
  · intro row bit
    let j := bit.castLE S.resultCount_le
    have hw : row.val * S.width + bit.val < B.width := block_address_lt row j
    rw [B.carryAlong_core _ _ hw]
    change (S.replicate (2*n)).contents (S.packBlocks args) S.depth (row.val*S.width+j.val) = _
    rw [S.replicate_contents args S.depth row j]
    exact (S.eval_eq_contents (args row) bit).symm.trans
      (wordSubtractSchedule_eval (left row) (right row) bit)
  · intro bit
    exact (B.carryAlong_retained _ _ le_rfl bit).trans (hden bit)


/-- The packed correction words are the modular coefficients of C(d) − p. -/
theorem polynomialOneMinusSchedule_eval {q : ℕ} (p : GaussianModPolynomial q) (d : Word q)
    (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    (polynomialOneMinusSchedule q).circuit.eval (polynomialWithDenominatorBits p d) i =
      polynomialWithDenominatorBits (C (algebraMap (Word q) _ d) - p) d i := by
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let S := wordSubtractSchedule q
  let T := polynomialOneMinusFrame q
  let B := correctionBank q
  let source := polynomialWithDenominatorBits p d
  let target := C (algebraMap (Word q) (QuadraticAlgebra (Word q) (-1) 0) d) - p
  obtain ⟨read, den⟩ := polynomialOneMinusFrame_read p d
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (polynomialOneMinusGather q i.val).eval (T.contents source T.depth) =
    polynomialWithDenominatorBits target d i
  by_cases h : i.val < G
  · rw [polynomialOneMinusGather, ite_eq_left h, AddressedGate.eval]
    let j : Fin G := ⟨i.val, h⟩
    obtain ⟨im, k, bit, e⟩ := exists_gaussianCoefficientAddress j
    let row : Fin (2*n) := ⟨im.toNat * n + k.val, by
      have hk := k.isLt
      cases im <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, zero_add,
        one_mul] <;> omega⟩
    have haddr : i.val = row.val * n + bit.val := by
      change j.val = _
      rw [e]
      unfold gaussianCoefficientAddress
      dsimp only [row,n]
      ring
    have hd : i.val / n = row.val := haddr ▸ block_address_div row bit
    have hm : i.val % n = bit.val := haddr ▸ block_address_mod row bit
    rw [hd, hm, read row bit]
    have eq : i = (⟨gaussianCoefficientAddress q im k.val bit.val,
      gaussianCoefficientAddress_lt im k bit⟩ : Fin G).castLE (Nat.le_add_right _ _) := Fin.ext e
    rw [eq, polynomialWithDenominatorBits_numerator, gaussianPolynomialBits_component,
      coeff_sub, coeff_C]
    have ht : decide (n ≤ row.val) = im := by
      have hk := k.isLt
      change decide (n ≤ im.toNat * n + k.val) = im
      cases im
      · rw [Bool.toNat_false, zero_mul, zero_add, decide_eq_false (not_le.mpr hk)]
      · rw [Bool.toNat_true, one_mul, decide_eq_true (Nat.le_add_right _ _)]
    have hval : row.val % n = k.val := by
      change (im.toNat * n + k.val) % n = _
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    rw [ht, hval]
    congr 1
    have hn : n ≠ 0 := (Nat.two_pow_pos q).ne'
    cases im <;> by_cases h0 : k.val = 0 <;>
      simp [row, h0, PolynomialSystems.QuadraticComponents.component,
        QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im]
    exact fun h => (hn h).elim
  · let j : Fin n := ⟨i.val - G, by have hi := i.isLt; omega⟩
    have e : i = ⟨G + j.val, Nat.add_lt_add_left j.isLt G⟩ :=
      Fin.ext (by change i.val = G + (i.val - G); omega)
    have hh := polynomialDenominatorBits_read target d j
    rw [polynomialOneMinusGather, ite_eq_right h, AddressedGate.eval]
    change T.contents source T.depth (B.width + j.val) = _
    rw [den j, e]
    exact hh.symm

/-- The correction directory uses the same subtraction layout at every coefficient. -/
theorem polynomialOneMinusDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => polynomialOneMinusSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let L := (c 2).mul n
  let G := (c 2).mul (n.mul n)
  let N := G.add n
  let S := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  let B := S.replicate L
  have T : LayerDirectory (fun x => polynomialOneMinusFrame (q x)) := by
    apply (LayerDirectory.source N).routeCarryAlong B n
    · intro shape layer wire hs _ hw
      let w := n.comp hs
      let l := S.width.comp hs
      let j := hw.div l
      let k := hw.mod l
      let zero := DirectoryGate.constant false
      exact .branch (k.lt w) (.branch (j.eq (c 0)) (.copy ((G.comp hs).add k)) zero)
        (.branch (k.lt ((c 2).mul w)) (.copy ((j.mul w).add (k.sub w))) zero)
    · intro shape layer wire hs _ hw
      exact .copy ((G.comp hs).add hw)
  apply T.routeInto (LayerDirectory.source N)
  intro shape layer wire hs _ hw
  let g := G.comp hs
  let w := n.comp hs
  exact .branch (hw.lt g) (.copy (((hw.div w).mul (S.width.comp hs)).add (hw.mod w)))
    (.copy ((B.width.comp hs).add (hw.sub g)))

end RelativizedClasses
