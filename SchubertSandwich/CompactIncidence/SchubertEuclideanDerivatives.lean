import SchubertSandwich.CompactIncidence.CoordinateDifferentialBounds
import SchubertSandwich.CompactIncidence.MarkerDifferential
import SchubertSandwich.CompactIncidence.SchubertMap
import SchubertSandwich.RationalRotations.JetLinear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean differentials of the canonical Schubert maps

The real coordinate maps retain their function carriers. Conjugating
by the standard Euclidean coordinate equivalences changes only the norms used
to measure their derivatives.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation RationalRotations
open scoped Classical

/-- The canonical source reindex after forgetting the Euclidean coordinate norm. -/
def schubertEuclideanSource {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    EuclideanSpace ℝ (Fin (2 * (n * n))) →L[ℝ]
      (Fin (schubertWords u v w).dimension → ℝ) :=
  (schubertSourceReindex u v w hbalanced).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * (n * n)) => ℝ)).toContinuousLinearMap

/-- The canonical coordinate map with Euclidean source and target norms. -/
def schubertEuclideanCoords {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    EuclideanSpace ℝ (Fin (2 * (n * n))) → EuclideanSpace ℝ (Fin (2 * (n * n))) :=
  fun x => WithLp.toLp 2 (schubertCoords u v w hbalanced (WithLp.ofLp x))

/-- The canonical branch marker with the Euclidean source norm. -/
def schubertEuclideanMarker {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    EuclideanSpace ℝ (Fin (2 * (n * n))) → ℝ :=
  fun x => schubertBranchMarker u v w hbalanced (WithLp.ofLp x)

/-- The Euclidean coordinate map is globally smooth. -/
theorem contDiff_schubertEuclideanCoords {n : ℕ} (k : WithTop ℕ∞)
    (u v w : Equiv.Perm (Fin n)) (hbalanced : length w = length u + length v) :
    ContDiff ℝ k (schubertEuclideanCoords u v w hbalanced) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * (n * n)) => ℝ)).symm.contDiff.comp
    ((contDiff_schubertCoords k u v w hbalanced).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * (n * n)) => ℝ)).contDiff)

/-- The Euclidean branch marker is globally smooth. -/
theorem contDiff_schubertEuclideanMarker {n : ℕ} (k : WithTop ℕ∞)
    (u v w : Equiv.Perm (Fin n)) (hbalanced : length w = length u + length v) :
    ContDiff ℝ k (schubertEuclideanMarker u v w hbalanced) :=
  (contDiff_schubertBranchMarker k u v w hbalanced).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * (n * n)) => ℝ)).contDiff

/-- The prescribed source reindex preserves the Euclidean size of every direction. -/
theorem schubertEuclideanSource_norm {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (a : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    Real.sqrt (∑ i, (schubertEuclideanSource u v w hbalanced a i) ^ 2) = ‖a‖ := by
  change Real.sqrt (∑ i, (WithLp.ofLp a
    (finCongr (schubertWords_dimension u v w hbalanced) i)) ^ 2) = ‖a‖
  rw [(finCongr (schubertWords_dimension u v w hbalanced)).sum_comp
    (fun i => (WithLp.ofLp a i) ^ 2)]
  simpa only [Real.norm_eq_abs, sq_abs] using (PiLp.norm_eq_of_L2 a).symm

/-- The canonical Euclidean coordinate differential has the global bound `20d`. -/
theorem norm_fderiv_schubertEucCoords_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x a : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (schubertEuclideanCoords u v w hbalanced) x a‖ ≤
      20 * ((2 * (n * n) : ℕ) : ℝ) * ‖a‖ := by
  let d := 2 * (n * n)
  let words := schubertWords u v w
  let S := schubertEuclideanSource u v w hbalanced
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  let f := incidenceCoords (incidenceRho u) words
  have hdf : Differentiable ℝ f :=
    (contDiff_incidenceCoords 2 (incidenceRho u) words).differentiable (by norm_num)
  have hcomp : Differentiable ℝ (fun y => f (S y)) := hdf.comp S.differentiable
  have hdim : (words.dimension : ℝ) = (d : ℝ) := by
    exact_mod_cast schubertWords_dimension u v w hbalanced
  have hSnorm : Real.sqrt (∑ i : Fin words.dimension, (S a i) ^ 2) = ‖a‖ :=
    schubertEuclideanSource_norm u v w hbalanced a
  have hraw : ‖fderiv ℝ f (S x) (S a)‖ ≤ 20 * Real.sqrt (d : ℝ) * ‖a‖ := by
    simpa only [hdim, hSnorm] using!
      norm_fderiv_incidenceCoords_euclidean_le (incidenceRho_mem_unitaryGroup u) words (S x) (S a)
  change ‖fderiv ℝ (fun y => T (f (S y))) x a‖ ≤ 20 * (d : ℝ) * ‖a‖
  rw [fderiv_linear_comp_apply T (hcomp x) a,
    fderiv_comp_linear_apply S (hdf (S x)) a]
  calc
    ‖T (fderiv ℝ f (S x) (S a))‖ ≤ Real.sqrt (d : ℝ) * ‖fderiv ℝ f (S x) (S a)‖ :=
      norm_toLp_two_le _
    _ ≤ Real.sqrt (d : ℝ) * (20 * Real.sqrt (d : ℝ) * ‖a‖) :=
      mul_le_mul_of_nonneg_left hraw (Real.sqrt_nonneg _)
    _ = 20 * (d : ℝ) * ‖a‖ := by
      rw [show Real.sqrt (d : ℝ) * (20 * Real.sqrt (d : ℝ) * ‖a‖) =
        20 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * ‖a‖ by ring,
        Real.mul_self_sqrt (Nat.cast_nonneg d)]

/-- The canonical marker differential inherits the global bound `80n sqrt(d)`. -/
theorem norm_fderiv_schubertEucMarker_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x a : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (schubertEuclideanMarker u v w hbalanced) x a‖ ≤
      80 * (n : ℝ) * Real.sqrt ((2 * (n * n) : ℕ) : ℝ) * ‖a‖ := by
  let words := schubertWords u v w
  let S := schubertEuclideanSource u v w hbalanced
  let f := branchMarker (incidenceRho u) words
  have hdf : Differentiable ℝ f :=
    (contDiff_branchMarker 2 (incidenceRho u) words).differentiable (by norm_num)
  have hdim : (words.dimension : ℝ) = ((2 * (n * n) : ℕ) : ℝ) := by
    exact_mod_cast schubertWords_dimension u v w hbalanced
  have hSnorm : Real.sqrt (∑ i : Fin words.dimension, (S a i) ^ 2) = ‖a‖ :=
    schubertEuclideanSource_norm u v w hbalanced a
  change ‖fderiv ℝ (fun y => f (S y)) x a‖ ≤ _
  rw [fderiv_comp_linear_apply S (hdf (S x)) a]
  simpa only [hdim, hSnorm] using!
    norm_fderiv_branchMarker_euclidean_le (incidenceRho_mem_unitaryGroup u) words (S x) (S a)

/-- The canonical Euclidean coordinate Hessian has the global bound `400d sqrt(d)`. -/
theorem norm_second_schubertEucCoords_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x a b : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanCoords u v w hbalanced)) x a b‖ ≤
      400 * ((2 * (n * n) : ℕ) : ℝ) * Real.sqrt ((2 * (n * n) : ℕ) : ℝ) * ‖a‖ * ‖b‖ := by
  let d := 2 * (n * n)
  let words := schubertWords u v w
  let S := schubertEuclideanSource u v w hbalanced
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  let f := incidenceCoords (incidenceRho u) words
  have hf : ContDiff ℝ 2 f := contDiff_incidenceCoords 2 (incidenceRho u) words
  have hcomp : ContDiff ℝ 2 (fun y => f (S y)) := hf.comp S.contDiff
  have hdim : (words.dimension : ℝ) = (d : ℝ) := by
    exact_mod_cast schubertWords_dimension u v w hbalanced
  have hAnorm : Real.sqrt (∑ i : Fin words.dimension, (S a i) ^ 2) = ‖a‖ :=
    schubertEuclideanSource_norm u v w hbalanced a
  have hBnorm : Real.sqrt (∑ i : Fin words.dimension, (S b i) ^ 2) = ‖b‖ :=
    schubertEuclideanSource_norm u v w hbalanced b
  have hraw : ‖fderiv ℝ (fderiv ℝ f) (S x) (S a) (S b)‖ ≤
      400 * (d : ℝ) * ‖a‖ * ‖b‖ := by
    simpa only [hdim, hAnorm, hBnorm] using!
      incidenceCoords.second_euclidean_bound
        (incidenceRho_mem_unitaryGroup u) words (S x) (S a) (S b)
  change ‖fderiv ℝ (fderiv ℝ (fun y => T (f (S y)))) x a b‖ ≤
    400 * (d : ℝ) * Real.sqrt (d : ℝ) * ‖a‖ * ‖b‖
  rw [secondFDeriv_linear_comp_apply T hcomp x a b,
    secondFDeriv_comp_linear_apply S hf x a b]
  calc
    ‖T (fderiv ℝ (fderiv ℝ f) (S x) (S a) (S b))‖ ≤
        Real.sqrt (d : ℝ) * ‖fderiv ℝ (fderiv ℝ f) (S x) (S a) (S b)‖ := norm_toLp_two_le _
    _ ≤ Real.sqrt (d : ℝ) * (400 * (d : ℝ) * ‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left hraw (Real.sqrt_nonneg _)
    _ = 400 * (d : ℝ) * Real.sqrt (d : ℝ) * ‖a‖ * ‖b‖ := by ring

/-- The canonical marker Hessian inherits the global bound `1600nd`. -/
theorem norm_second_schubertEucMarker_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x a b : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanMarker u v w hbalanced)) x a b‖ ≤
      1600 * (n : ℝ) * ((2 * (n * n) : ℕ) : ℝ) * ‖a‖ * ‖b‖ := by
  let words := schubertWords u v w
  let S := schubertEuclideanSource u v w hbalanced
  let f := branchMarker (incidenceRho u) words
  have hf : ContDiff ℝ 2 f := contDiff_branchMarker 2 (incidenceRho u) words
  have hdim : (words.dimension : ℝ) = ((2 * (n * n) : ℕ) : ℝ) := by
    exact_mod_cast schubertWords_dimension u v w hbalanced
  have hAnorm : Real.sqrt (∑ i : Fin words.dimension, (S a i) ^ 2) = ‖a‖ :=
    schubertEuclideanSource_norm u v w hbalanced a
  have hBnorm : Real.sqrt (∑ i : Fin words.dimension, (S b i) ^ 2) = ‖b‖ :=
    schubertEuclideanSource_norm u v w hbalanced b
  change ‖fderiv ℝ (fderiv ℝ (fun y => f (S y))) x a b‖ ≤ _
  rw [secondFDeriv_comp_linear_apply S hf x a b]
  simpa only [hdim, hAnorm, hBnorm] using!
    branchMarker.second_euclidean_bound
      (incidenceRho_mem_unitaryGroup u) words (S x) (S a) (S b)

end CompactIncidence
