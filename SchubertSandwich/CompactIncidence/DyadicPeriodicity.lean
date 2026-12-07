import SchubertSandwich.CompactIncidence.SchubertJetPeriodicity
import Mathlib.Data.Int.Interval

/-! # Exact dyadic normalization of periodic angular coordinates

The algorithm changes only angular numerators, using Euclidean remainder
with the original positive dyadic denominator. The source prefix test is
proved at the source producers. Integer periods preserve complete second
jets of W, F and p.
-/

namespace CompactIncidence

open RationalRotations Schubert.FinPermutation
open scoped Matrix.Norms.Frobenius

/-- The sole scalar normalization step keeps a radius and reduces an angle's numerator. -/
def dyadicNormalizeInteger (radial : Prop) [Decidable radial] (exponent : ℕ) (p : ℤ) : ℤ :=
  if radial then p else p % (2 : ℤ) ^ exponent

/-- Exact algorithmic normalization: keep radii and reduce angles modulo one. -/
def dyadicNormalizeNumerator {d : ℕ} (radialCount exponent : ℕ)
    (p : Fin d → ℤ) (i : Fin d) : ℤ :=
  dyadicNormalizeInteger (i.val < radialCount) exponent (p i)

/-- The integer angular shift induced by the exact normalization algorithm. -/
def dyadicNormalizationShift {d : ℕ} (radialCount exponent : ℕ)
    (p : Fin d → ℤ) (i : Fin d) : ℤ :=
  if i.val < radialCount then 0 else -(p i / (2 : ℤ) ^ exponent)

/-- Radius coordinates acquire no integer shift. -/
theorem dyadicNormalizationShift_radial {d : ℕ} (b exponent : ℕ)
    (p : Fin d → ℤ) (i : Fin d) (hi : i.val < b) :
    dyadicNormalizationShift b exponent p i = 0 := ite_eq_left hi

/-- Normalization is exactly translation by an integer vector, including negative inputs. -/
theorem dyadicNormalizeNumerator_div_shift {d : ℕ} (b exponent : ℕ)
    (p : Fin d → ℤ) (i : Fin d) :
    (dyadicNormalizeNumerator b exponent p i : ℝ) / (2 : ℝ) ^ exponent =
      (p i : ℝ) / (2 : ℝ) ^ exponent + dyadicNormalizationShift b exponent p i := by
  by_cases hi : i.val < b
  · simp [dyadicNormalizeNumerator, dyadicNormalizeInteger, dyadicNormalizationShift, hi]
  · have hInt := Int.emod_add_mul_ediv (p i) ((2 : ℤ) ^ exponent)
    have hreal : ((p i % (2 : ℤ) ^ exponent : ℤ) : ℝ) +
        (2 : ℝ) ^ exponent * ((p i / (2 : ℤ) ^ exponent : ℤ) : ℝ) = p i := by
      exact_mod_cast hInt
    simp only [dyadicNormalizeNumerator, dyadicNormalizeInteger, dyadicNormalizationShift,
      ite_eq_right hi, Int.cast_neg]
    rw [← sub_eq_add_neg]
    apply (div_eq_iff (by positivity : (2 : ℝ) ^ exponent ≠ 0)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ exponent ≠ 0)]
    linarith

/-- Exact emod normalization preserves all value, first and second jet entries
of the canonical W, F and branch marker. -/
theorem schubertJets_dyadicNormalize {n : ℕ} {ι : Type*}
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (directions : ι → Fin (2 * (n * n)) → ℝ) (exponent : ℕ)
    (p : Fin (2 * (n * n)) → ℤ) :
    secondJet directions (schubertIncidence u v w hb)
        (fun i => (dyadicNormalizeNumerator (n * (n - 1)) exponent p i : ℝ) /
          (2 : ℝ) ^ exponent) =
      secondJet directions (schubertIncidence u v w hb)
        (fun i => (p i : ℝ) / (2 : ℝ) ^ exponent) ∧
    secondJet directions (schubertCoords u v w hb)
        (fun i => (dyadicNormalizeNumerator (n * (n - 1)) exponent p i : ℝ) /
          (2 : ℝ) ^ exponent) =
      secondJet directions (schubertCoords u v w hb)
        (fun i => (p i : ℝ) / (2 : ℝ) ^ exponent) ∧
    secondJet directions (schubertBranchMarker u v w hb)
        (fun i => (dyadicNormalizeNumerator (n * (n - 1)) exponent p i : ℝ) /
          (2 : ℝ) ^ exponent) =
      secondJet directions (schubertBranchMarker u v w hb)
        (fun i => (p i : ℝ) / (2 : ℝ) ^ exponent) := by
  have hr : ∀ i : Fin (schubertWords u v w).size,
      dyadicNormalizationShift (n * (n - 1)) exponent p
        (finCongr (schubertWords_dimension u v w hb)
          (sourceIndexEquiv (schubertWords u v w) (.inl i))) = 0 := by
    intro i
    apply dyadicNormalizationShift_radial
    apply (schubertSource_radial_iff u v w hb _).mp
    exact ⟨i, rfl⟩
  have heq : (fun i => (dyadicNormalizeNumerator (n * (n - 1)) exponent p i : ℝ) /
      (2 : ℝ) ^ exponent) = fun i => (p i : ℝ) / (2 : ℝ) ^ exponent +
        dyadicNormalizationShift (n * (n - 1)) exponent p i :=
    funext (dyadicNormalizeNumerator_div_shift _ exponent p)
  rw [heq]
  exact schubertJets_add_integer_angles u v w hb directions
    (fun i => (p i : ℝ) / (2 : ℝ) ^ exponent)
    (dyadicNormalizationShift (n * (n - 1)) exponent p) hr

end CompactIncidence
