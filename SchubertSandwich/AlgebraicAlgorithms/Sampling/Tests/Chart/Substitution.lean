import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.FactorRouting
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.BoundedUnaryAddress

/-! # Fixed membership and power addresses for homogenized chart substitution -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The first coordinate supplies the complementary homogeneous power. -/
def chartCoordinatePower (n base degree term coordinate : ℕ) : ℕ :=
  if coordinate = 0 then degree - exponentAddressDegree n base term
  else term / base ^ min n (coordinate - 1) % base

/-- Each input atom has coefficient polynomials followed by a common tuple
of numerator and denominator polynomials of the chart. -/
abbrev chartSubstitutionSource (q n : ℕ) : LayerSchedule :=
  let N := 2 ^ q
  bitSource ((N * N + (n + 1)) * (N * N))

/-- One factor copies the original coefficient, and the remaining factors
copy exactly the prescribed numbers of chart-coordinate polynomials. -/
def chartSubstitutionFactorGate (q n base degree row term factor bit : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  if factor = 0 then
    if term < base ^ n ∧ exponentAddressDegree n base term ≤ degree then
      .copy ((row * N + term) * W + bit)
    else .constant false
  else
    let step := factor - 1
    let coordinate := step / (degree + 1)
    let number := step % (degree + 1)
    if coordinate < n + 1 ∧ number < chartCoordinatePower n base degree term coordinate then
      .copy ((N * N + coordinate) * W + bit)
    else .constant (decide (bit = 0))

/-- One padded polynomial bank computes the whole family of chart sign polynomials. -/
abbrev chartSubstitutionSchedule (q n base degree : ℕ) : LayerSchedule :=
  polynomialProductSums (chartSubstitutionSource q n) q
    (polynomialProductFactorRoute q (chartSubstitutionFactorGate q n base degree))

private theorem chartCoordinatePower_directory
    {n base degree term coordinate : List Bool → ℕ} (hn : UnaryFn n)
    (hb : DirectoryNat base) (hd : DirectoryNat degree) (ht : DirectoryNat term)
    (hc : DirectoryNat coordinate) :
    DirectoryNat (fun x => chartCoordinatePower (n x) (base x) (degree x) (term x)
      (coordinate x)) :=
  let e := DirectoryNat.exponentDegree hn hb ht
  let c := (hc.sub (.constant 1)).minUnary hn
  DirectoryNat.branch (hc.eq (.constant 0)) (hd.sub e) (DirectoryNat.exponentDigit hb ht c)

private theorem chartSubstitutionFactorGate_directory
    {q n base degree row term factor bit : List Bool → ℕ} (hq : UnaryFn q) (hn : UnaryFn n)
    (hb : DirectoryNat base) (hd : DirectoryNat degree) (hr : DirectoryNat row)
    (ht : DirectoryNat term) (hf : DirectoryNat factor) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => chartSubstitutionFactorGate (q x) (n x) (base x) (degree x)
      (row x) (term x) (factor x) (bit x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let stride := hd.add (.constant 1)
  let step := hf.sub (.constant 1)
  let c := step.div stride
  let u := DirectoryNat.ofUnary (hn.add (.const 1))
  let hasTerm := (ht.lt (hb.powUnary hn)).and ((DirectoryNat.exponentDegree hn hb ht).le hd)
  let power := chartCoordinatePower_directory hn hb hd ht c
  let useChart := (c.lt u).and ((step.mod stride).lt power)
  exact .branch (hf.eq (.constant 0))
    (.branch hasTerm (.copy ((((hr.mul N).add ht).mul W).add hi)) (.constant false))
    (.branch useChart (.copy ((((N.mul N).add c).mul W).add hi)) (.test (hi.eq (.constant 0))))

/-- The product tree and coordinate read addresses have one compact directory. -/
theorem chartSubstitutionDirectory {q n base degree : List Bool → ℕ} (hq : UnaryFn q)
    (hn : UnaryFn n)
    (hb : DirectoryNat base) (hd : DirectoryNat degree) :
    LayerDirectory (fun x => chartSubstitutionSchedule (q x) (n x) (base x) (degree x)) := by
  let N := DirectoryNat.twoPow hq
  let S := LayerDirectory.source
    (((N.mul N).add (DirectoryNat.ofUnary (hn.add (.const 1)))).mul (N.mul N))
  apply polynomialProductSumsDirectory S hq
  apply polynomialProductFactorDirectory hq
  intro shape row term factor bit hshape hr ht hf hi
  exact chartSubstitutionFactorGate_directory (hq.comp hshape) (hn.comp hshape)
    (hb.comp hshape) (hd.comp hshape) hr ht hf hi

end RelativizedClasses
