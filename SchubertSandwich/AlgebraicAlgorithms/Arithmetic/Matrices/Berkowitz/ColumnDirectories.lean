import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.OperandDirectories

/-! # Compact addresses for the unsigned columns and the Toeplitz factors -/

namespace PolynomialSystems.Berkowitz

open Complexity RelativizedClasses

/-- Compute the gate for one bit of the padded Toeplitz factor from the factor, row and column
indices. -/
theorem toeplitzFactorGate_directory {q n r : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat n) (hr : DirectoryNat r) {i j b : (x : List Bool) → Fin (2 ^ q x)}
    (hi : DirectoryNat (fun x => (i x).val)) (hj : DirectoryNat (fun x => (j x).val))
    (hb : DirectoryNat (fun x => (b x).val)) :
    DirectoryGate (fun x => toeplitzFactorGate (q x) (n x) (r x) (i x) (j x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let W := (wordSubtractDirectory hq).width
  let zero := DirectoryGate.constant false
  have one : DirectoryGate (fun x => .constant (modularBit 1 (b x))) :=
    (DirectoryGate.test (hb.eq (DirectoryNat.constant 0))).equal (fun x => by rw [modularBit_one])
  have hBounds := (((hi.lt ((hn.add (DirectoryNat.constant 1)).sub hr)).and (hj.lt (hn.sub hr))).and
    (hj.le hi))
  have hCopy := DirectoryGate.copy ((((hr.mul N).add (hi.sub hj)).mul W).add hb)
  let diag := (hi.eq (DirectoryNat.constant 0)).and (hj.eq (DirectoryNat.constant 0))
  have h := DirectoryGate.branch (hr.lt hn)
    (.branch hBounds (.branch (hi.eq hj) one hCopy) zero)
    (.branch (hr.eq hn) (.branch diag one zero) (matrixIdentity_literal_directory hi hj hb))
  exact h.equal fun x => by simp only [toeplitzFactorGate, and_assoc]

/-- Compute a directory for the unsigned column bit selected from the diagonal or moment grid. -/
theorem unsignedColumnGate_directory {q n : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat n) {r e b : (x : List Bool) → Fin (2 ^ q x)}
    (hr : DirectoryNat (fun x => (r x).val)) (he : DirectoryNat (fun x => (e x).val))
    (hb : DirectoryNat (fun x => (b x).val)) :
    DirectoryGate (fun x => unsignedColumnGate (q x) (n x) (r x) (e x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let hq' := hq.add (UnaryFn.const 1)
  let W := (matrixProductBankDirectory hq hq').width
  let core := ((N.mul N).mul W)
  let diag := ((((hr.mul N).add hr).mul N).add hb)
  let address := ((((hr.mul N).add (he.sub (DirectoryNat.constant 2))).mul W).add hb)
  let zero := DirectoryGate.constant false
  exact .branch (hr.lt hn) (.branch (he.eq (DirectoryNat.constant 0)) zero
    (.branch (he.eq (DirectoryNat.constant 1)) (.copy (core.add diag)) (.copy address))) zero

end PolynomialSystems.Berkowitz
