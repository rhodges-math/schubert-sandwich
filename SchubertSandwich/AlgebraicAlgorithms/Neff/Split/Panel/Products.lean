import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.ScaledPolynomialProductArm
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PolynomialInverse

/-! # Both reciprocal products in a quotient's Taylor jet -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q

/-- The first two operands precede the constant reciprocal in the common frame. -/
def panelProductOperands (left right reciprocal : GaussianScaledPolynomial) (i : Fin 3) :
    GaussianScaledPolynomial :=
  if i.val = 0 then left else if i.val = 1 then right else reciprocal

/-- The numerator and denominator products use separate blocks and the same reciprocal. -/
abbrev panelProductSchedule (q : ℕ) : LayerSchedule :=
  (scaledPolynomialProductArm q 3 0 2).parallelPair (scaledPolynomialProductArm q 3 2 1)

/-- The first output is the shifted numerator multiplied by the reciprocal. -/
theorem panelProductSchedule_first {q : ℕ} (left right reciprocal : GaussianScaledPolynomial)
    (i : Fin (W q)) :
    (panelProductSchedule q).circuit.eval
      (scaledPolynomialRecordsBits (panelProductOperands left right reciprocal))
      (i.castLE (Nat.le_add_right _ _)) = scaledPolynomialRecordBits (left.mul reciprocal) i := by
  rw [LayerSchedule.parallelPair_left (a := scaledPolynomialProductArm q 3 0 2)
    (b := scaledPolynomialProductArm q 3 2 1) rfl]
  exact scaledPolynomialProductArm_eval (panelProductOperands left right reciprocal) 0 2 i

/-- The second output is the reciprocal times the shifted denominator. -/
theorem panelProductSchedule_second {q : ℕ} (left right reciprocal : GaussianScaledPolynomial)
    (i : Fin (W q)) :
    (panelProductSchedule q).circuit.eval
      (scaledPolynomialRecordsBits (panelProductOperands left right reciprocal))
      ⟨W q + i.val, Nat.add_lt_add_left i.isLt _⟩ = scaledPolynomialRecordBits (reciprocal.mul
        right) i := by
  rw [LayerSchedule.parallelPair_right (a := scaledPolynomialProductArm q 3 0 2)
    (b := scaledPolynomialProductArm q 3 2 1) rfl]
  exact scaledPolynomialProductArm_eval (panelProductOperands left right reciprocal) 2 1 i

/-- Compact addressing also selects which two records each product arm reads. -/
theorem panelProductDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => panelProductSchedule (q x)) := by
  let c := DirectoryNat.constant
  exact (scaledPolynomialProductArmDirectory hq (c 3) (c 0) (c 2)).parallelPair
    (scaledPolynomialProductArmDirectory hq (c 3) (c 2) (c 1))

/-- Read the shifted denominator and compute its constant reciprocal. -/
abbrev panelInverseArm (q : ℕ) : LayerSchedule :=
  (bitSource (2 * W q)).routeInto (polynomialCoefficientReciprocalSchedule q 0)
    (fun i => .copy (W q + i))

/-- On one common input, keep both shifts and compute the additional reciprocal. -/
abbrev panelInverseBank (q : ℕ) : LayerSchedule :=
  (bitSource (2 * W q)).parallelPair (panelInverseArm q)

/-- Rigidity of the denominator's constant term makes the reciprocal branch valid. -/
theorem panelInverseArm_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (left right : GaussianScaledPolynomial)
    (h : 0 < (right.readCoeff 0).squaredNumeratorNorm) (i : Fin (W q)) :
    (panelInverseArm q).circuit.eval
      (carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right)) i =
      scaledPolynomialRecordBits (GaussianScaledPolynomial.constant (right.readCoeff 0).inv) i := by
  let A := bitSource (2 * W q)
  let B := polynomialCoefficientReciprocalSchedule q 0
  let L := scaledPolynomialRecordBits (q := q) left
  let R := scaledPolynomialRecordBits (q := q) right
  have pack : (fun k : Fin (W q) =>
      (AddressedGate.copy (W q + k.val)).eval (A.contents (carryInputs L R) 0)) = R :=
    funext (bitSource_carryInputs_second L R)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change B.contents _ B.depth i.val = _
  rw [pack, ← B.eval_eq_contents]
  exact coefficientReciprocalSchedule_eval hq right ⟨0, Nat.two_pow_pos q⟩ h i

/-- Pass the two original records plus the constant reciprocal into the product arms. -/
abbrev panelReciprocalProducts (q : ℕ) : LayerSchedule :=
  (panelInverseBank q).routeInto (panelProductSchedule q) AddressedGate.copy

private theorem inverseBank_load {q : ℕ} (hq : 3 ≤ 2 ^ q) (left right : GaussianScaledPolynomial)
    (h : 0 < (right.readCoeff 0).squaredNumeratorNorm) :
    let input := carryInputs (scaledPolynomialRecordBits (q := q) left) (scaledPolynomialRecordBits
      right)
    let S := panelInverseBank q
    let inverse := GaussianScaledPolynomial.constant (right.readCoeff 0).inv
    (fun j : Fin (3 * W q) => S.contents input S.depth j.val) =
      scaledPolynomialRecordsBits (panelProductOperands left right inverse) := by
  intro input S inverse
  funext j
  obtain ⟨row, bit, he⟩ := exists_block_address j
  let A := bitSource (2 * W q)
  let B := panelInverseArm q
  let L := scaledPolynomialRecordBits (q := q) left
  let R := scaledPolynomialRecordBits (q := q) right
  let values := panelProductOperands left right inverse
  have e : j = ⟨row.val * W q + bit.val, block_address_lt row bit⟩ := Fin.ext he
  rw [e]
  have hb := scaledPolynomialRecordsBits_at values row bit
  rw [bitSource_contents _ ⟨row.val * W q + bit.val, block_address_lt row bit⟩] at hb
  change _ = scaledPolynomialRecordsBits values ⟨row.val * W q + bit.val, block_address_lt row bit⟩
  rw [hb]
  change S.contents input S.depth (row.val * W q + bit.val) = scaledPolynomialRecordBits
    (if row.val = 0 then left else if row.val = 1 then right else inverse) bit
  by_cases r0 : row.val = 0
  · let k : Fin (2 * W q) := bit.castLE (by omega)
    have eq := LayerSchedule.parallelPair_left (a := A) (b := B) rfl input k
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at eq
    rw [ite_eq_left r0, r0, zero_mul, zero_add]
    exact eq.trans (bitSource_carryInputs_first L R bit)
  · by_cases r1 : row.val = 1
    · let k : Fin (2 * W q) := ⟨W q + bit.val, by have h := bit.isLt; omega⟩
      have eq := LayerSchedule.parallelPair_left (a := A) (b := B) rfl input k
      rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at eq
      rw [ite_eq_right r0, ite_eq_left r1, r1, one_mul]
      exact eq.trans (bitSource_carryInputs_second L R bit)
    · have r2 : row.val = 2 := by have hr := row.isLt; omega
      have eq := LayerSchedule.parallelPair_right (a := A) (b := B) rfl input bit
      rw [LayerSchedule.eval_eq_contents] at eq
      rw [ite_eq_right r0, ite_eq_right r1, r2]
      exact eq.trans (panelInverseArm_eval hq left right h bit)

/-- The reciprocal products compose with any packed pair of centered polynomials. -/
theorem panelReciprocalProducts_load {q : ℕ} (hq : 3 ≤ 2 ^ q) (left right
    : GaussianScaledPolynomial)
    (h : 0 < (right.readCoeff 0).squaredNumeratorNorm) (i : Fin (2 * W q)) :
    let V := GaussianScaledPolynomial.constant (right.readCoeff 0).inv
    (panelReciprocalProducts q).circuit.eval
      (carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right))
      (i.cast (by change 2 * W q = W q + W q; omega)) =
        carryInputs (scaledPolynomialRecordBits (left.mul V)) (scaledPolynomialRecordBits
          (V.mul right)) i := by
  intro V
  let J := panelProductSchedule q
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change J.contents _ J.depth i.val = _
  have hload : (fun j : Fin J.literalCount => (AddressedGate.copy j.val).eval
      ((panelInverseBank q).contents
        (carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right))
        (panelInverseBank q).depth)) =
      scaledPolynomialRecordsBits (panelProductOperands left right V) := by
    funext j
    exact congrFun (inverseBank_load hq left right h) ⟨j.val, j.isLt⟩
  rw [hload, carryInputs]
  by_cases hi : i.val < W q
  · rw [dite_eq_left hi]
    have e := panelProductSchedule_first left right V ⟨i.val, hi⟩
    rw [LayerSchedule.eval_eq_contents] at e
    exact e
  · rw [dite_eq_right hi]
    let j : Fin (W q) := ⟨i.val - W q, by have hh : i.val < 2 * W q := i.isLt; omega⟩
    have e := panelProductSchedule_second left right V j
    rw [LayerSchedule.eval_eq_contents] at e
    refine Eq.trans ?_ e
    congr 1
    change i.val = W q + (i.val - W q)
    omega

/-- The two retained shifts and all three operations have a compact descriptor. -/
theorem panelReciprocalProductsDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => panelReciprocalProducts (q x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let w := ((c 2).mul (n.mul n)).add n
  let x := LayerDirectory.source ((c 2).mul w)
  have inv : LayerDirectory (fun s => panelInverseArm (q s)) := by
    apply x.routeInto (polynomialCoefficientReciprocalDirectory hq (c 0))
    intro shape layer wire hs _ hw
    exact .copy ((w.comp hs).add hw)
  apply (x.parallelPair inv).routeInto (panelProductDirectory hq)
  intro shape layer wire hs _ hw
  exact .copy hw

end RelativizedClasses