import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.Worker
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.DispatchRead

/-! # Read the exact selected circuit using the common normalization capacity -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The in-cap positive raw degree selects the normalized numerator, denominator and both degree
tags. -/
theorem neffNormalizedProjectionSchedule_reads {q cap bits workspace clock : ℕ} {p : Polynomial ℤ}
    (hp : p ≠ 0) (hPos : 0 < p.natDegree) (hDegCap : p.natDegree ≤ cap)
    (hCoeff : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ bits)
    (hCapacity : integerMultiplicityCapacity (neffRootMatrixSize cap) cap bits < 2 ^ q)
    (hResources : ∀ i : Fin (2 ^ q),
      let A := neffMaskedLayerArm (neffNormalizedRawMask q).width (neffNormalizedCoordinatePayload
        q)
        (neffNormalizedCoordinateArm q i.val (neffNormalizedProjectionWorker q cap bits i.val))
          (.copy i.val)
      A.width ≤ workspace ∧ A.depth ≤ clock) :
    let S := neffNormalizedProjectionSchedule q cap bits workspace clock
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    NeffNormalizedCoordinateReads p q (S.contents input S.depth) := by
  intro S input
  let d := p.natDegree
  let size := neffRootMatrixSize cap
  let N := neffProjectionNormalizeSchedule q size d (integerMultiplicityScaleBits size d bits)
  let F := neffNormalizedRawMask q
  let A := neffNormalizedCoordinateLoad q N
  let args := fun j : Fin F.width => F.contents input F.depth j.val
  have hWorker : neffNormalizedProjectionWorker q cap bits d = N := by
    unfold neffNormalizedProjectionWorker
    rw [min_eq_left hDegCap]
  have hC : integerMultiplicityCapacity size d bits < 2 ^ q :=
    (neffIntegerMultiplicityCapacity_mono hDegCap (le_rfl : bits ≤ bits)).trans_lt hCapacity
  have hBits : bits + 1 < 2 ^ q := by
    unfold integerMultiplicityCapacity at hC
    dsimp only at hC
    omega
  have hCoeffs (j : ℕ) : |p.coeff j| ≤ (2 : ℤ) ^ bits := by exact_mod_cast hCoeff j
  obtain ⟨hDegree, hFit⟩ := neffProjectionNormalizeInput_fits hC hCoeffs
  have hSize : d + d ≤ size := by unfold size neffRootMatrixSize; omega
  have hSize' : d + 1 ≤ size := by unfold size neffRootMatrixSize; omega
  have hRead := neffNormalizedCoordinateLoad_contents (q := q) N
    (neffProjectionNormalize_literalCount _ _ _ _) input
  have hLoad : A.contents args A.depth = N.contents input N.depth := hRead
  have hNum (i : Fin (2 ^ q * 2 ^ q)) : A.contents args A.depth i.val =
      polynomialPrefixBits ((neffProjectionSplitNumerator p).map (Int.castRingHom (Word q))) i := by
    obtain ⟨row, bit, hIndex⟩ := exists_block_address i
    have hi : i = polynomialPrefixAddress row bit := Fin.ext hIndex
    rw [hi, polynomialPrefixBits_at, coeff_map, Int.coe_castRingHom, hLoad]
    exact neffProjectionNormalize_numerator hC hSize hSize' hDegree hp rfl hPos hCoeffs hFit row bit
  have hDen (bit : Fin (2 ^ q)) : A.contents args A.depth (2 ^ q * 2 ^ q + bit.val) =
      modularBit (p.leadingCoeff.natAbs : Word q) bit := by
    rw [hLoad, modularBit_natCast]
    exact neffProjectionNormalize_denominator hC hSize hSize' hDegree hp rfl hPos hCoeffs hFit bit
  let B := neffNormalizedCoordinateTags A q d
  have hTags : NeffNormalizedCoordinateReads p q (B.contents args B.depth) :=
    neffNormalizedCoordinateTags_reads (source := A) (q := q) (bits := bits) hp hDegree hBits hCoeff
      args hNum hDen
  apply hTags.transfer
  intro i
  have h := neffNormalizeDispatch_selected hp hFit hDegree
    (neffNormalizedProjectionWorker q cap bits) hResources i
  let T := neffNormalizedCoordinateArm q d (neffNormalizedProjectionWorker q cap bits d)
  change S.contents input S.depth i.val = T.contents args T.depth i.val at h
  unfold T at h
  rwa [hWorker] at h

end RelativizedClasses
