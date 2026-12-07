import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.DerivativeIdentity
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionFromBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.RetainedResultantPartial
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.BoundedUnaryAddress

/-! # Uniform projected coefficient circuits for one chart -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The unshifted circuit serves slot zero. The other slots differentiate
the raw resultant in the ordered retained linear-form coordinates. -/
def projectionCoordinateShift (n base slot : ℕ) : ℕ :=
  let index := slot % (n + 1)
  if index = 0 then 0 else base ^ (index + 1)

/-- The binary directory computes the radix shift for an individual projection coordinate. -/
theorem projectionCoordinateShift_directory {n base slot : List Bool → ℕ}
    (hn : UnaryFn n) (hb : DirectoryNat base) (hs : DirectoryNat slot) :
    DirectoryNat (fun x => projectionCoordinateShift (n x) (base x) (slot x)) := by
  let index := hs.mod (DirectoryNat.ofUnary (hn.add (.const 1)))
  let i := (DirectoryNat.minUnary hn index).of_eq (g := fun x => slot x % (n x + 1)) fun x =>
    min_eq_right (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
  exact DirectoryNat.branch (index.eq (.constant 0)) (.constant 0) (hb.powUnary (i.add (.const 1)))

/-- Each slot uses the same derivative and projection dimensions. -/
abbrev projectionCoordinateWorker (q n count base outer inner lift direction slot : ℕ)
    : LayerSchedule :=
  let D := radixDerivativeSchedule q count base (projectionCoordinateShift n base slot)
  momentProjectionFromBank D q n count base outer inner lift (2 ^ q) direction

/-- Changing the selected coordinate leaves the projection circuit width unchanged. -/
theorem projectionCoordinateWorker_width (q n count base outer inner lift direction slot : ℕ) :
    (projectionCoordinateWorker q n count base outer inner lift direction slot).width =
      (projectionCoordinateWorker q n count base outer inner lift direction 0).width := by
  simp only

/-- Changing the selected coordinate leaves the projection circuit depth unchanged. -/
theorem projectionCoordinateWorker_depth (q n count base outer inner lift direction slot : ℕ) :
    (projectionCoordinateWorker q n count base outer inner lift direction slot).depth =
      (projectionCoordinateWorker q n count base outer inner lift direction 0).depth := by
  simp only

/-- The bit directory of a projection circuit is computed from its numeric parameters. -/
theorem projectionCoordinateWorker_directory {q n count base outer inner lift direction slot
    : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hc : DirectoryNat count) (hb : DirectoryNat base)
    (ho : DirectoryNat outer) (hi : DirectoryNat inner) (hl : DirectoryNat lift)
    (ha : DirectoryNat direction) (hs : DirectoryNat slot) :
    LayerDirectory (fun x => projectionCoordinateWorker (q x) (n x) (count x) (base x) (outer x)
      (inner x) (lift x) (direction x) (slot x)) :=
  momentProjectionFromBank_directory
    (radixDerivativeScheduleDirectory hq hc hb (projectionCoordinateShift_directory hn hb hs))
    hq hn hc hb ho hi hl (DirectoryNat.twoPow hq) ha

end RelativizedClasses
