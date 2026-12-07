import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Layout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Subtraction and exponent multiplication for the outer gradient pencil -/

namespace RelativizedClasses

open Complexity

/-- There is one parameter word for each gradient equation and spatial monomial. -/
abbrev outerPencilWords (q n base : ℕ) : ℕ := (n * base ^ n) * 2 ^ q

/-- Load the two operands of the outer deformation. The shape supplies the
negative pure-power coefficient when its inner and base exponents are zero. -/
def outerPencilSubtractRoute (q n base : ℕ) (perturbation : ℕ → ℕ → ℕ → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let arithmeticWidth := (wordSubtractSchedule q).width
  let position := wire / arithmeticWidth
  let bit := wire % arithmeticWidth
  let a := outerPencilAddress q n base position
  if a.active then
    if bit < N then
      if a.outer = 0 then .copy (a.priorIndex * N + bit)
      else perturbation position a.shiftedSpatial bit
    else if bit < 2 * N ∧ a.outer = 1 then .copy (a.priorIndex * N + (bit - N))
    else .constant false
  else .constant false

/-- Feed the subtraction output and the derivative's integer factor to the product bank. -/
def outerPencilProductRoute (q n base wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let arithmeticWidth := (productSchedule q).width
  let position := wire / arithmeticWidth
  let bit := wire % arithmeticWidth
  if bit < N then .copy (position * (wordSubtractSchedule q).width + bit)
  else if bit < 2 * N then .constant ((outerPencilAddress q n base position).degreeFactor.testBit
    (bit - N))
  else .constant false

/-- Compute the signed coefficient difference and multiply by the incremented exponent. -/
abbrev outerPencilBank (S : LayerSchedule) (q n base : ℕ)
    (perturbation : ℕ → ℕ → ℕ → AddressedGate) : LayerSchedule :=
  let V := outerPencilWords q n base
  let D := S.routeInto ((wordSubtractSchedule q).replicate V)
    (outerPencilSubtractRoute q n base perturbation)
  D.routeInto ((productSchedule q).replicate V) (outerPencilProductRoute q n base)

/-- The outer pencil bank has a directory from its source and perturbation gate directory. -/
theorem outerPencilBank_directory {S : List Bool → LayerSchedule} {q n base : List Bool → ℕ}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hn : UnaryFn n) (hb : DirectoryNat base)
    {perturbation : List Bool → ℕ → ℕ → ℕ → AddressedGate}
    (hP : ∀ {shape : List Bool → List Bool} {position spatial bit : List Bool → ℕ},
      shape ∈ FP → DirectoryNat position → DirectoryNat spatial → DirectoryNat bit →
      DirectoryGate (fun x => perturbation (shape x) (position x) (spatial x) (bit x))) :
    LayerDirectory (fun x => outerPencilBank (S x) (q x) (n x) (base x) (perturbation x)) := by
  let N := DirectoryNat.twoPow hq
  let V := ((DirectoryNat.ofUnary hn).mul (hb.powUnary hn)).mul N
  let sub := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  let mul := productDirectory hq
  apply (hS.routeInto (sub.replicate V) ?_).routeInto (mul.replicate V)
  · intro shape layer wire hshape _ hwire
    let width := mul.width.comp hshape
    let p := hwire.div width
    let i := hwire.mod width
    let w := N.comp hshape
    let two := (DirectoryNat.constant 2).mul w
    obtain ⟨_, _, _, _, factor, _, _⟩ :=
      outerPencilAddress_directory (hq.comp hshape) (hn.comp hshape) (hb.comp hshape) p
    exact .branch (i.lt w) (.copy ((p.mul (sub.width.comp hshape)).add i))
      (.branch (i.lt two) (.test (factor.testBit (i.sub w))) (.constant false))
  · intro shape layer wire hshape _ hwire
    let width := sub.width.comp hshape
    let p := hwire.div width
    let i := hwire.mod width
    let w := N.comp hshape
    let two := (DirectoryNat.constant 2).mul w
    obtain ⟨_, outer, _, spatial, _, index, active⟩ :=
      outerPencilAddress_directory (hq.comp hshape) (hn.comp hshape) (hb.comp hshape) p
    exact .branch active
      (.branch (i.lt w) (.branch (outer.eq (.constant 0)) (.copy ((index.mul w).add i))
        (hP hshape p spatial i))
        (.branch ((i.lt two).and (outer.eq (.constant 1)))
          (.copy ((index.mul w).add (i.sub w))) (.constant false)))
      (.constant false)

end RelativizedClasses
