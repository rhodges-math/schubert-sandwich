import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.TruncatedConvolution
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Size

/-! # A fixed-width schedule for truncated convolution -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

/-- The pair of coefficients at each index occupies two adjacent words. -/
abbrev convolutionSource (q : ℕ) : LayerSchedule := bitSource (2 ^ q * (2 * 2 ^ q))

/-- Route the two coefficient banks into the appropriate matrix coordinates. -/
def convolutionMatrixRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let cell := wire / (2 * n)
  let row := cell / n
  let col := cell % n
  let bit := wire % (2 * n)
  if bit < n then
    if col ≤ row then .copy ((row - col) * (2 * n) + bit) else .constant false
  else
    if col = 0 then .copy (row * (2 * n) + bit) else .constant false

/-- Gather the first column of the product into the coefficient prefix. -/
def convolutionResultRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  .copy ((wire / n * n) * (wordSumSchedule q).width + wire % n)

/-- Route the two coefficient arrays, multiply the matrices, and collect the first column. -/
abbrev convolutionSchedule (q : ℕ) : LayerSchedule :=
  ((convolutionSource q).routeInto (matrixProductSchedule q) (convolutionMatrixRoute q)).routeInto
    (bitSource (2 ^ q * 2 ^ q)) (convolutionResultRoute q)

/-- Pack two interleaved modular coefficient words per index. -/
def convolutionInputs {q : ℕ} (p r : (ZMod (2 ^ (2 ^ q)))[X])
    (wire : Fin (convolutionSource q).literalCount) : Bool :=
  let n := 2 ^ q
  let k := wire.val / (2 * n)
  carryInputs (modularBit (p.coeff k)) (modularBit (r.coeff k))
    ⟨wire.val % (2 * n), Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))⟩

/-- Look up a pair of coefficient words by its index and local bit address. -/
theorem convolutionSource_read {q : ℕ} (p r : (ZMod (2 ^ (2 ^ q)))[X])
    (k : Fin (2 ^ q)) (s : Fin (2 * 2 ^ q)) :
    (convolutionSource q).contents (convolutionInputs p r) 0 (k.val * (2 * 2 ^ q) + s.val) =
      carryInputs (modularBit (p.coeff k.val)) (modularBit (r.coeff k.val)) s := by
  let j : Fin (convolutionSource q).literalCount :=
    ⟨k.val * (2 * 2 ^ q) + s.val, block_address_lt k s⟩
  change (bitSource _).contents (convolutionInputs p r) 0 j.val = _
  rw [bitSource_contents]
  simp only [convolutionInputs, j, block_address_div k s, block_address_mod k s]

private theorem convolutionMatrixRoute_packed {q : ℕ} (p r : (ZMod (2 ^ (2 ^ q)))[X]) :
    (fun w : Fin (matrixProductSchedule q).literalCount =>
      (convolutionMatrixRoute q w.val).eval ((convolutionSource q).contents (convolutionInputs
        p r) 0)) =
      matrixProductInputs (convolutionToeplitz p (2 ^ q)) (convolutionColumn r (2 ^ q)) := by
  funext w
  let a : MatrixWord q := convolutionToeplitz p (2 ^ q)
  let b : MatrixWord q := convolutionColumn r (2 ^ q)
  obtain ⟨c, s, he⟩ := exists_block_address
    (show Fin (((2 ^ q) * (2 ^ q)) * (2 * 2 ^ q)) from w)
  obtain ⟨i, j, rfl⟩ := exists_matrixCell c
  have hM := matrixProductSource_read a b i j s
  have hw : ((matrixCell i j).val * (2 * 2 ^ q) + s.val) < (matrixProductSource q).literalCount :=
    block_address_lt (matrixCell i j) s
  have he' : w.val = (matrixCell i j).val * (2 * 2 ^ q) + s.val := he
  have hread : matrixProductInputs a b w =
      carryInputs (modularBit (a i j)) (modularBit (b i j)) s := by
    rw [LayerSchedule.contents, dite_eq_left hw] at hM
    have hx : w = ⟨(matrixCell i j).val * (2 * 2 ^ q) + s.val, hw⟩ := Fin.ext he'
    rw [hx]
    exact hM
  change (convolutionMatrixRoute q w.val).eval _ = matrixProductInputs a b w
  rw [hread, he']
  have hd : (matrixCell i j).val / (2 ^ q) = i.val := block_address_div i j
  have hm : (matrixCell i j).val % (2 ^ q) = j.val := block_address_mod i j
  simp only [convolutionMatrixRoute, block_address_div (matrixCell i j) s,
    block_address_mod (matrixCell i j) s, hd, hm]
  by_cases h : s.val < (2 ^ q)
  · rw [ite_eq_left h]
    by_cases hc : j.val ≤ i.val
    · rw [ite_eq_left hc, AddressedGate.eval]
      let k : Fin (2 ^ q) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
      change (convolutionSource q).contents (convolutionInputs p r) 0
        (k.val * (2 * 2 ^ q) + s.val) = _
      rw [convolutionSource_read]
      simp only [a, convolutionToeplitz, ite_eq_left hc, carryInputs, dite_eq_left h, k]
    · rw [ite_eq_right hc, AddressedGate.eval]
      simp only [a, convolutionToeplitz, ite_eq_right hc, carryInputs, dite_eq_left h, modularBit,
        ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right h]
    by_cases hc : j.val = 0
    · rw [ite_eq_left hc, AddressedGate.eval, convolutionSource_read]
      simp only [b, convolutionColumn, ite_eq_left hc, carryInputs, dite_eq_right h]
    · rw [ite_eq_right hc, AddressedGate.eval]
      simp only [b, convolutionColumn, ite_eq_right hc, carryInputs, dite_eq_right h, modularBit,
        ZMod.val_zero, Nat.zero_testBit]

/-- Each retained coefficient is exactly the corresponding product coefficient modulo the word
base. -/
theorem convolutionSchedule_eval {q : ℕ} (p r : (ZMod (2 ^ (2 ^ q)))[X])
    (i j : Fin (2 ^ q)) :
    (convolutionSchedule q).circuit.eval (convolutionInputs p r) ⟨i.val * 2 ^ q + j.val,
      block_address_lt i j⟩ = modularBit ((p * r).coeff i.val) j := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  let k : Fin (2 ^ q * 2 ^ q) := ⟨i.val * 2 ^ q + j.val, block_address_lt i j⟩
  change (bitSource _).contents _ 0 k.val = _
  rw [bitSource_contents]
  simp only [convolutionResultRoute, k, block_address_div i j, block_address_mod i j,
    AddressedGate.eval]
  rw [LayerSchedule.routeInto_contents]
  change (matrixProductSchedule q).contents
    (fun w => (convolutionMatrixRoute q w.val).eval ((convolutionSource q).contents
      (convolutionInputs p r) 0)) (matrixProductSchedule q).depth _ = _
  rw [convolutionMatrixRoute_packed]
  let f := convolutionToeplitz p (2 ^ q)
  let g := convolutionColumn r (2 ^ q)
  change (matrixProductSchedule q).contents (matrixProductInputs f g) (matrixProductSchedule
    q).depth
    ((matrixCell i 0).val * (wordSumSchedule q).width + j.val) = _
  rw [matrixProductSchedule_contents, convolutionMatrix_coeff]

/-- The two wiring layers add constant depth to the matrix computation. -/
theorem convolutionSchedule_depth (q : ℕ) :
    (convolutionSchedule q).depth = 5 + 2 * (q * (2 * q + 9)) := by
  change 0 + (1 + (matrixProductSchedule q).depth) + (1 + 0) = _
  rw [matrixProductSchedule_depth]
  omega

/-- The wired convolution retains the product's polynomial width bound. -/
theorem convolutionSchedule_width_le (q : ℕ) :
    (convolutionSchedule q).width ≤ 2 ^ (6 * q + 4) := by
  change max (max (2 ^ q * (2 * 2 ^ q)) (matrixProductSchedule q).width) (2 ^ q * 2 ^ q) ≤ _
  have h1 : 2 ^ q * (2 * 2 ^ q) ≤ 2 ^ (6 * q + 4) := by
    change 2 ^ q * (2 ^ 1 * 2 ^ q) ≤ _
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ q * 2 ^ q ≤ 2 ^ (6 * q + 4) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact max_le (max_le h1 (matrixProductSchedule_width_le q)) h2

end RelativizedClasses
