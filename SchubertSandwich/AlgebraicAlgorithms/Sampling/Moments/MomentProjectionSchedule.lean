import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.EvalDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FactorBankRouting

/-! # Routing the two factors of each projected resultant coefficient -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A single address selects the outer, inner, and lift coefficients for a chart. -/
def projectedResultantCoefficientAddress (n base outer inner lift output term : ℕ) : ℕ :=
  (term % base + base * (lift + base * (term / base))) +
    base ^ (n + 2) * (outer + base * (inner + base * (output / base)))

/-- Gate one reads a resultant coefficient and gate two reads a moment power.
The fixed univariate degree is the low digit of the output index. -/
def momentProjectionFactorGate (q n base outer inner lift output term factor bit : ℕ)
    : AddressedGate :=
  let count := base ^ (n + 1)
  let addr := projectedResultantCoefficientAddress n base outer inner lift output term
  let e := momentProjectionExponent n base term
  if factor = 0 then
    if term < count ∧ term % base = output % base ∧ addr < 2 ^ q then
      .copy ((powerBank q).width + (addr * 2 ^ q + bit))
    else .constant false
  else if factor = 1 then
    if e < 2 ^ q then .copy (e * (powerSchedule q 0 q).width + bit) else .constant false
  else .constant (decide (bit = 0))

/-- Only the coefficients are routed after the common directional power table. -/
abbrev momentProjectionSchedule (q n base outer inner lift : ℕ) : LayerSchedule :=
  wordProductSums (polynomialEvalFrame q) q
    (wordProductFactorRoute q (momentProjectionFactorGate q n base outer inner lift))

private theorem momentProjectionFactorGate_directory
    {q n base outer inner lift out term j bit : List Bool → ℕ} (hq : UnaryFn q) (hn : UnaryFn n)
    (hb : DirectoryNat base) (ha : DirectoryNat outer) (ht : DirectoryNat inner)
      (hl : DirectoryNat lift)
    (ho : DirectoryNat out) (hx : DirectoryNat term) (hj : DirectoryNat j) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => momentProjectionFactorGate (q x) (n x) (base x) (outer x) (inner x)
      (lift x) (out x) (term x) (j x) (bit x)) := by
  let N := DirectoryNat.twoPow hq
  let count := hb.powUnary (hn.add (.const 1))
  let low := (hx.mod hb).add (hb.mul (hl.add (hb.mul (hx.div hb))))
  let high := ha.add (hb.mul (ht.add (hb.mul (ho.div hb))))
  let addr := low.add ((hb.powUnary (hn.add (.const 2))).mul high)
  let E := DirectoryNat.momentProjectionExponent hn hb hx
  let coefBit := ((powerBankDirectory hq).width).add ((addr.mul N).add hi)
  let powerBit := (E.mul ((modularPowerDirectory hq (.constant 0) (.ofUnary hq)).width)).add hi
  exact .branch (hj.eq (.constant 0))
    (.branch ((hx.lt count).and (((hx.mod hb).eq (ho.mod hb)).and (addr.lt N)))
      (.copy coefBit) (.constant false))
    (.branch (hj.eq (.constant 1))
      (.branch (E.lt N) (.copy powerBit) (.constant false)) (.test (hi.eq (.constant 0))))

/-- The projection circuit has a compact directory for all chart parameters. -/
theorem momentProjectionDirectory {q n base outer inner lift : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : DirectoryNat base) (ha : DirectoryNat outer)
    (ht : DirectoryNat inner) (hl : DirectoryNat lift) :
    LayerDirectory (fun x => momentProjectionSchedule (q x) (n x) (base x) (outer x) (inner x)
      (lift x)) := by
  apply wordProductSumsDirectory (polynomialEvalFrameDirectory hq) hq
  apply wordProductFactorDirectory hq
  intro shape o term j bit hs ho hx hj hi
  exact momentProjectionFactorGate_directory (hq.comp hs) (hn.comp hs) (hb.comp hs)
    (ha.comp hs) (ht.comp hs) (hl.comp hs) ho hx hj hi

end RelativizedClasses
