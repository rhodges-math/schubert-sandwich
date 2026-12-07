import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.BoundedUnaryAddress
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatSum

/-! # Addresses of the gradient equation coefficients in the outer deformation -/

namespace RelativizedClasses

open Complexity

/-- The equation, its shifted spatial monomial, and the two deformation indices. -/
structure OuterPencilAddress where
  /-- The gradient equation index. -/
  equation : ℕ
  /-- The outer deformation exponent. -/
  outer : ℕ
  /-- The inner deformation exponent. -/
  inner : ℕ
  /-- The spatial monomial address before differentiation. -/
  shiftedSpatial : ℕ
  /-- The exponent multiplying the differentiated coefficient. -/
  degreeFactor : ℕ
  /-- The packed coefficient address before the derivative. -/
  priorIndex : ℕ
  /-- Whether the address selects a term in the derivative. -/
  active : Bool

/-- One coefficient position uses the retained spatial exponent and the entire
parameter exponent. The same radix is used before and after the derivative. -/
def outerPencilAddress (q n base position : ℕ) : OuterPencilAddress :=
  let N := 2 ^ q
  let spatialCount := base ^ n
  let linearCount := base ^ (n + 1)
  let eqn := min n (position / N / spatialCount)
  let spatial := position / N % spatialCount
  let param := position % N
  let outer := param / linearCount % base
  let inner := param / linearCount / base % base
  let rest := param / linearCount / base / base
  let shift := base ^ eqn
  let degree := spatial / shift % base + 1
  let moved := spatial + shift
  let previous := inner + base * (moved + spatialCount * rest)
  { equation := eqn, outer, inner, shiftedSpatial := moved, degreeFactor := degree,
    priorIndex := previous,
    active := decide (eqn < n ∧ param % linearCount = 0 ∧ outer < 2 ∧ degree < base
      ∧ previous < N) }

/-- The address fields and guards are compact integer computations. -/
theorem outerPencilAddress_directory {q n base position : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : DirectoryNat base) (hp : DirectoryNat position) :
    DirectoryNat (fun x => (outerPencilAddress (q x) (n x) (base x) (position x)).equation) ∧
    DirectoryNat (fun x => (outerPencilAddress (q x) (n x) (base x) (position x)).outer) ∧
    DirectoryNat (fun x => (outerPencilAddress (q x) (n x) (base x) (position x)).inner) ∧
    DirectoryNat (fun x => (outerPencilAddress (q x) (n x) (base x) (position x)).shiftedSpatial) ∧
    DirectoryNat (fun x => (outerPencilAddress (q x) (n x) (base x) (position x)).degreeFactor) ∧
    DirectoryNat (fun x => (outerPencilAddress (q x) (n x) (base x) (position x)).priorIndex) ∧
    FPPred (fun x => (outerPencilAddress (q x) (n x) (base x) (position x)).active = true) := by
  let N := DirectoryNat.twoPow hq
  let spatialCount := hb.powUnary hn
  let linearCount := hb.powUnary (hn.add (.const 1))
  let eqn := DirectoryNat.minUnary hn ((hp.div N).div spatialCount)
  let spatial := (hp.div N).mod spatialCount
  let param := hp.mod N
  let outer := (param.div linearCount).mod hb
  let inner := ((param.div linearCount).div hb).mod hb
  let rest := ((param.div linearCount).div hb).div hb
  let shift := hb.powUnary eqn
  let degree := ((spatial.div shift).mod hb).add (.constant 1)
  let moved := spatial.add shift
  let previous := inner.add (hb.mul (moved.add (spatialCount.mul rest)))
  let active := ((DirectoryNat.ofUnary eqn).lt (DirectoryNat.ofUnary hn)).and
    (((param.mod linearCount).eq (.constant 0)).and
      ((outer.lt (.constant 2)).and ((degree.lt hb).and (previous.lt N))))
  exact ⟨DirectoryNat.ofUnary eqn, outer, inner, moved, degree, previous,
    active.of_iff (fun _ => Iff.of_eq decide_eq_true_eq.symm)⟩

end RelativizedClasses
