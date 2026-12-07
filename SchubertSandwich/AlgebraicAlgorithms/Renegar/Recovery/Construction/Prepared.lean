import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Cramer
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.StablePair

/-! # A tensor pair shares its chart's already computed sparse query words -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The activity and exponent fields come from the current candidate bank. -/
def recoveryPreparedRegisters (q wordStart : ℕ) (active : ℕ → ℕ) : SturmMomentRegisters where
  active := active
  queryBit _ _ := 0
  wordBit j b := wordStart + (j * 2 ^ q + b)

/-- Prepare the Cramer input by matching each active exponent row to a sparse moment word and
loading the existing matrix. -/
noncomputable def recoveryPreparedCramer (S : LayerSchedule) (q t c m D matrixStart wordStart : ℕ)
    (active : ℕ → ℕ) (exponent : ℕ → ℕ → ℕ) : LayerSchedule :=
  sturmPhysicalCramer S q t c m exponent (sturmSparseExpectedExponent m D)
    (recoveryPreparedRegisters q wordStart active) matrixStart

/-- The prepared Cramer packing has a polynomial-time directory on the matrix, moment, activity and
exponent addresses. -/
theorem recoveryPreparedCramerDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t c m D matrixStart wordStart : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t)
      (hc : UnaryFn c)
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hMatrix : DirectoryNat matrixStart)
    (hWords : DirectoryNat wordStart) {active : List Bool → ℕ → ℕ}
    (hActive : SturmBitAddress active) {exponent : List Bool → ℕ → ℕ → ℕ} (hExponent
      : SturmExponentAddress exponent) :
    LayerDirectory (fun x => recoveryPreparedCramer (S x) (q x) (t x) (c x) (m x) (D x)
      (matrixStart x) (wordStart x) (active x) (exponent x)) := by
  apply sturmPhysicalCramerDirectory hS hq ht hc hm hExponent (sturmSparseExpectedExponentDirectory
    hm hD) _ hMatrix
  exact {
    active := hActive
    queryBit := fun _ _ _ => .constant 0
    wordBit := fun hs hj hb => (hWords.comp hs).add ((hj.mul ((DirectoryNat.twoPow hq).comp
      hs)).add hb) }

/-- With exact word and matrix registers, the prepared prefix encodes that matrix and the matching
sparse moments. -/
theorem recoveryPreparedCramer_prefix {R : Type*} [CommRing R] {q t c m D : ℕ}
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hCapacity : 2 * m ≤ 2 ^ c)
    (f : R →+* ℝ) (p : Polynomial R) (tests : Fin m → Polynomial R)
    (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (matrixStart wordStart : ℕ) (activeAddr : ℕ → ℕ) (expAddr : ℕ → ℕ → ℕ)
    (A : MatrixWord q) (active : Fin (2 ^ q) → Bool) (exp : Fin (2 ^ q) → Fin m → Fin 3)
    (hSupport : ∀ row, (ternaryQuerySupport (exp row)).card ≤ sparseSturmSupport D)
    (hActive : ∀ row, S.contents input S.depth (activeAddr row.val) = active row)
    (hExponents : ∀ row, active row = true →
      SturmExponentRowReads (fun k => S.contents input S.depth (expAddr row.val k)) (exp row))
    (hWords : ∀ (j : Fin (2 ^ t)) (b : Fin (2 ^ q)),
      S.contents input S.depth (wordStart + (j.val * 2 ^ q + b.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests q t j) b)
    (hMatrix : ∀ i : Fin (matrixBitWidth q),
      S.contents input S.depth (matrixStart + i.val) = matrixWordBits A i)
    (i : Fin (signCramerSource q).literalCount) :
    let T := recoveryPreparedCramer S q t c m D matrixStart wordStart activeAddr expAddr
    let b : Fin (2 ^ q) → ZMod (2 ^ (2 ^ q)) := fun row => if active row then
      (signMoment (p.map f).roots.toFinset (fun x j => SignType.sign (((tests j).map f).eval x))
        (exp row) : ℤ)
      else 0
    T.contents input T.depth i.val = signCramerInputs A b i := by
  intro T b
  let id := fun row => sturmSparseMomentKey hSize (exp row) (hSupport row)
  have hKeys (row : Fin (2 ^ q)) (ha : active row = true) :
      SturmUniqueKey (sturmSparseExpectedExponent m D) m
        (fun k => S.contents input S.depth (expAddr row.val k)) (id row) :=
    sturmSparseExpectedExponent_unique _ (exp row) (hSupport row) hSize (hExponents row ha)
  have hFrame := sturmPhysicalCramer_prefix S hCapacity expAddr (sturmSparseExpectedExponent m D)
    (recoveryPreparedRegisters q wordStart activeAddr) matrixStart input A active id hActive hKeys
    (sturmSparseMomentWords (D := D) f p tests q t) hWords hMatrix i
  refine hFrame.trans (congrArg (fun v => signCramerInputs A v i) (funext fun row => ?_))
  change (if active row then sturmSparseMomentWords (D := D) f p tests q t (id row) else 0) = b row
  rw [show sturmSparseMomentWords (D := D) f p tests q t (id row) = _ from
    sturmSparseMomentWords_key_unconditional f p tests q hSize (exp row) (hSupport row)]

end RelativizedClasses
