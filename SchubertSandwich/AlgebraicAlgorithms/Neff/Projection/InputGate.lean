import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Seed

/-! # Route a prepared real polynomial to a split arm's input registers -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Real coefficient words can be strided in the preceding layer. The imaginary plane is zero. -/
def neffProjectionInputGate (q numBase stride denBase wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let plane := N * N
  if wire < plane then .copy (numBase + (wire / N * stride + wire % N))
  else if wire < 2 * plane then .constant false
  else .copy (denBase + (wire - 2 * plane))

/-- Compute the coefficient router from the word width and the given source offsets and stride. -/
theorem neffProjectionInputGate_directory {q numBase stride denBase wire : List Bool → ℕ}
    (hq : UnaryFn q) (hn : DirectoryNat numBase) (hs : DirectoryNat stride) (hd : DirectoryNat
      denBase)
    (hw : DirectoryNat wire) :
    DirectoryGate (fun x => neffProjectionInputGate (q x) (numBase x) (stride x) (denBase x)
      (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let plane := N.mul N
  let both := (DirectoryNat.constant 2).mul plane
  exact .branch (hw.lt plane) (.copy (hn.add (((hw.div N).mul hs).add (hw.mod N))))
    (.branch (hw.lt both) (.constant false) (.copy (hd.add (hw.sub both))))

/-- A real coefficient wire reads the indicated bit at its strided numerator address. -/
theorem neffProjectionInputGate_real {q numBase stride denBase : ℕ} (read : ℕ → Bool)
    (degree bit : Fin (2 ^ q)) :
    (neffProjectionInputGate q numBase stride denBase
      (gaussianCoefficientAddress q false degree.val bit.val)).eval read =
      read (numBase + (degree.val * stride + bit.val)) := by
  have h : degree.val * 2 ^ q + bit.val < 2 ^ q * 2 ^ q := block_address_lt degree bit
  simp only [neffProjectionInputGate, gaussianCoefficientAddress, Bool.toNat_false, zero_mul,
    zero_add,
    ite_eq_left h, block_address_div degree bit, block_address_mod degree bit, AddressedGate.eval]

/-- The router writes zero in every imaginary coefficient wire for a real input polynomial. -/
theorem neffProjectionInputGate_imag {q numBase stride denBase : ℕ} (read : ℕ → Bool)
    (degree bit : Fin (2 ^ q)) :
    (neffProjectionInputGate q numBase stride denBase
      (gaussianCoefficientAddress q true degree.val bit.val)).eval read = false := by
  have h : degree.val * 2 ^ q + bit.val < 2 ^ q * 2 ^ q := block_address_lt degree bit
  have hLow : ¬ 2 ^ q * 2 ^ q + (degree.val * 2 ^ q + bit.val) < 2 ^ q * 2 ^ q := by omega
  have hHigh : 2 ^ q * 2 ^ q + (degree.val * 2 ^ q + bit.val) < 2 * (2 ^ q * 2 ^ q) := by omega
  simp only [neffProjectionInputGate, gaussianCoefficientAddress, Bool.toNat_true, one_mul,
    ite_eq_right hLow, ite_eq_left hHigh, AddressedGate.eval]

/-- Denominator wires read the shared denominator word at its source offset. -/
theorem neffProjectionInputGate_denominator {q numBase stride denBase : ℕ} (read : ℕ → Bool)
    (bit : Fin (2 ^ q)) :
    (neffProjectionInputGate q numBase stride denBase (gaussianCoefficientCapacity q +
      bit.val)).eval read =
      read (denBase + bit.val) := by
  have h : ¬ 2 * (2 ^ q * 2 ^ q) + bit.val < 2 ^ q * 2 ^ q := by omega
  have h' : ¬ 2 * (2 ^ q * 2 ^ q) + bit.val < 2 * (2 ^ q * 2 ^ q) := by omega
  simp only [neffProjectionInputGate, gaussianCoefficientCapacity, ite_eq_right h, ite_eq_right h',
    Nat.add_sub_cancel_left, AddressedGate.eval]

end RelativizedClasses
