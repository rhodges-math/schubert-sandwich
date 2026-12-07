import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedRem.Layout

/-! # Select the zero, low-degree, or cleared remainder row -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Prefix (q : ℕ) := 2 ^ q * 2 ^ q

/-- If the dividend is declared zero, return zero with denominator one. A
dividend below the divisor degree keeps its entire original row. -/
def sturmRemainderGuardGate (q count m n original : ℕ) (zeroDividend : Bool)
    (a : SturmRowPrefixLayout) (wire : ℕ) : AddressedGate :=
  let k := wire / Prefix q
  let bit := wire % Prefix q
  if zeroDividend then .constant (decide (wire = count * Prefix q))
  else if m < n then
    if k < count then .copy (original + (a.numerator + k * a.stride + bit))
    else .copy (original + (a.denominator + bit))
  else .copy wire

/-- The output is one exact remainder row followed by the original input registers. -/
def sturmGuardedRemainderStage (S : LayerSchedule) (q count ec width m n : ℕ)
    (zeroDividend : Bool) (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let size := sturmPackedRowWidth q count
  let off := (sturmRowArithmetic q ⟨true, m, n, 0⟩ count ec width).width
  let original := size + (size + (size + (size + off)))
  let T := sturmRemainderDifference S q count ec width m n a b
  sturmPackedOutput T size original S.width (sturmRemainderGuardGate q count m n original
    zeroDividend a)

/-- The remainder schedule has a polynomial-time directory with a polynomial-time test for a zero
dividend. -/
theorem sturmGuardedRemainderStage_directory {S : List Bool → LayerSchedule}
    {q count ec width m n : List Bool → ℕ} {zeroDividend : List Bool → Bool} {a b : List Bool →
      SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hm : DirectoryNat m) (hn : DirectoryNat n)
    (hz : FPPred (fun x => zeroDividend x = true))
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmGuardedRemainderStage (S x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (zeroDividend x) (a x) (b x)) := by
  let tag (x : List Bool) : SturmMatrixTag := ⟨true, m x, n x, 0⟩
  have hTrue : FPPred (fun x => (tag x).quotient = true) :=
    (FPPred.const True).of_iff (fun _ => by simp [tag])
  let off := (sturmRowArithmeticDirectory (t := tag) hq hTrue hm hn (.constant 0) hc he hw).width
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let size := (hc.add (.constant 1)).mul W
  let original := size.add (size.add (size.add (size.add off)))
  let T := sturmRemainderDifference_directory hS hq hc he hw hm hn ha hb
  apply sturmPackedOutputDirectory T size original hS.width
  intro shape layer wire hp _ hi
  let w := W.comp hp
  let k := hi.div w
  let bit := hi.mod w
  let c := hc.comp hp
  let addr := original.comp hp
  exact .branch (hz.comp hp) (.test (hi.eq (c.mul w)))
    (.branch ((hm.comp hp).lt (hn.comp hp))
      (.branch (k.lt c)
        (.copy (addr.add (((ha.numerator.comp hp).add (k.mul (ha.stride.comp hp))).add bit)))
        (.copy (addr.add ((ha.denominator.comp hp).add bit))))
      (.copy hi))

end RelativizedClasses
