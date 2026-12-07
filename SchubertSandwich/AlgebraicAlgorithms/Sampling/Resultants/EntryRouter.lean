import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.EntryAddress
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Gate

/-! # Compact instructions for a padded resultant matrix -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The input banks store contiguous coefficient records of a common width.
The affine-linear-form bank follows the equation banks. -/
noncomputable def resultantEntryGate (n base d width row col bit : ℕ) : AddressedGate :=
  let count := base ^ n
  match resultantEntryAddress n base d row col with
  | .zero => .constant false
  | .one => .constant (decide (bit = 0))
  | .equation i coefficient => .copy ((i * count + coefficient) * width + bit)
  | .linear coefficient => .copy ((n * count + coefficient) * width + bit)

/-- Only the compact exponent addresses are needed to compute the source
register for any coefficient bit. -/
theorem resultantEntryGate_directory {n base d width row col bit : List Bool → ℕ}
    (hn : UnaryFn n) (hb : DirectoryNat base) (hd : DirectoryNat d) (hw : DirectoryNat width)
    (hr : DirectoryNat row) (hc : DirectoryNat col) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => resultantEntryGate (n x) (base x) (d x) (width x) (row x) (col x)
      (bit x)) := by
  let u := DirectoryNat.ofUnary hn
  let N := hb.powUnary hn
  let degree := (u.mul (hd.sub (DirectoryNat.constant 1))).add (DirectoryNat.constant 1)
  let rowActive := (DirectoryNat.exponentDegree hn hb hr).le degree
  let colActive := (DirectoryNat.exponentDegree hn hb hc).le degree
  let pivotU := DirectoryNat.resultantPivotUnary hn hb hd hc
  let pivot := DirectoryNat.ofUnary pivotU
  let pivotIn := pivot.lt u
  let shift := hc.sub (hd.mul (hb.powUnary pivotU))
  let eqLe := DirectoryNat.exponentLE hn hb shift hr
  let linLe := DirectoryNat.exponentLE hn hb hc hr
  let readEq := DirectoryGate.copy ((((pivot.mul N).add (hr.sub shift)).mul hw).add hi)
  let readLin := DirectoryGate.copy ((((u.mul N).add (hr.sub hc)).mul hw).add hi)
  let zero := DirectoryGate.constant false
  let one := DirectoryGate.test (hi.eq (DirectoryNat.constant 0))
  let active := DirectoryGate.branch pivotIn (DirectoryGate.branch eqLe readEq zero)
    (DirectoryGate.branch linLe readLin zero)
  have h := DirectoryGate.branch rowActive (DirectoryGate.branch colActive active zero)
    (DirectoryGate.branch colActive zero (DirectoryGate.branch (hr.eq hc) one zero))
  apply h.equal
  intro x
  let q := base x
  let l := row x
  let r := col x
  let m := n x
  let s := resultantAddressPivot m q (d x) r
  let sh := r - (d x) * q ^ s
  change
    (if exponentAddressDegree m q l ≤ affineResultantDegree m (d x) then
      if exponentAddressDegree m q r ≤ affineResultantDegree m (d x) then
        if s < m then
          if exponentAtAddress (n := m) q sh ≤ exponentAtAddress q l then
            AddressedGate.copy ((s * q ^ m + (l - sh)) * width x + bit x)
          else .constant false
        else if exponentAtAddress (n := m) q r ≤ exponentAtAddress q l then
          .copy ((m * q ^ m + (l - r)) * width x + bit x) else .constant false
      else .constant false
    else if exponentAddressDegree m q r ≤ affineResultantDegree m (d x) then .constant false
    else if l = r then .constant (decide (bit x = 0)) else .constant false) =
      resultantEntryGate m q (d x) (width x) l r (bit x)
  dsimp only [s, sh, resultantEntryGate, resultantEntryAddress]
  split_ifs <;> rfl

end RelativizedClasses
