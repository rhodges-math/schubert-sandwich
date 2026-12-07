import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.PhysicalKeyFrame
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.CramerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.StablePair
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.PairDirectory

/-! # Read candidate exponents and sparse moments in one Cramer producer -/

namespace RelativizedClasses

open Complexity

/-- Compute the canonical row keys, select the words, and put the matrix first. -/
def sturmPhysicalCramer (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) (E : SturmMomentRegisters) (matrixBase : ℕ)
      : LayerSchedule :=
  let W := sturmPhysicalKey (bitSource S.width) q t c m exponent expected
  sturmMomentCramer (sturmPhysicalKeyFrame S q t c m exponent expected) q t
    (sturmPhysicalKeyRegisters W.width t E) (W.width + matrixBase)

/-- The physical Cramer prefix contains the given matrix and the moment words selected by the
exponent matching data. -/
theorem sturmPhysicalCramer_prefix (S : LayerSchedule) {q t c m : ℕ} (hCapacity : 2 * m ≤ 2 ^ c)
    (exponent : ℕ → ℕ → ℕ) (expected : SturmExpectedExponent) (E : SturmMomentRegisters)
    (matrixBase : ℕ) (input : Fin S.literalCount → Bool) (A : MatrixWord q)
    (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin (2 ^ t))
    (hActive : ∀ row, S.contents input S.depth (E.active row.val) = active row)
    (hKeys : ∀ row, active row = true →
      SturmUniqueKey expected m (fun b => S.contents input S.depth (exponent row.val b)) (id row))
    (words : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (hWords : ∀ j bit, S.contents input S.depth (E.wordBit j.val bit.val) = modularBit
      (words j) bit)
    (hMatrix : ∀ i : Fin (matrixBitWidth q), S.contents input S.depth (matrixBase + i.val)
      = matrixWordBits A i)
    (i : Fin (signCramerSource q).literalCount) :
    let T := sturmPhysicalCramer S q t c m exponent expected E matrixBase
    T.contents input T.depth i.val =
      signCramerInputs A (fun row => if active row then words (id row) else 0) i := by
  intro T
  let W := sturmPhysicalKey (bitSource S.width) q t c m exponent expected
  let F := sturmPhysicalKeyFrame S q t c m exponent expected
  let E' := sturmPhysicalKeyRegisters W.width t E
  have hKeyInput : SturmMomentKeyReads E' (F.contents input F.depth) active id :=
    sturmPhysicalKeyFrame_input S hCapacity exponent expected E input active id hActive hKeys
  refine sturmMomentCramer_prefix (S := F) E' (W.width + matrixBase) input A active id hKeyInput
    words ?_ ?_ i
  · intro j bit
    exact (sturmPhysicalKeyFrame_retained S q t c m exponent expected input _).trans (hWords j bit)
  · intro j
    rw [Nat.add_assoc]
    exact (sturmPhysicalKeyFrame_retained S q t c m exponent expected input _).trans (hMatrix j)

/-- The schedule packing physical query words and a matrix into Cramer inputs has a polynomial-time
directory. -/
theorem sturmPhysicalCramerDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t c m : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c)
      (hm : DirectoryNat m)
    {exponent : List Bool → ℕ → ℕ → ℕ} (hE : SturmExponentAddress exponent)
    {expected : List Bool → SturmExpectedExponent} (hX : SturmExpectedExponentDirectory expected)
    {E : List Bool → SturmMomentRegisters} (hR : SturmMomentRegisterDirectory E)
    {matrixBase : List Bool → ℕ} (hBase : DirectoryNat matrixBase) :
    LayerDirectory (fun x => sturmPhysicalCramer (S x) (q x) (t x) (c x) (m x)
      (exponent x) (expected x) (E x) (matrixBase x)) := by
  let W := sturmPhysicalKeyDirectory (LayerDirectory.source hS.width) hq ht hc hm hE hX
  have F := sturmPhysicalKeyFrameDirectory hS hq ht hc hm hE hX
  exact sturmMomentCramerDirectory F hq ht (sturmPhysicalKeyRegistersDirectory W.width ht hR)
    (W.width.add hBase)

end RelativizedClasses
