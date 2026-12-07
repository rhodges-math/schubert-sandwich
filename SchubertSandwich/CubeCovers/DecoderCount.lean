import SchubertSandwich.CubeCovers.BitCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic

/-! # Counting discrepancy pairs by the range of a decoder

A decoder covering the selected seed and witness pairs bounds their total count by the
number of descriptions. Saving `s` bits bounds the mean discrepancy by `2⁻ˢ`.
-/

namespace CubeCovers

open scoped BigOperators

/-- Covering the seed and witness pairs by a decoder bounds their total count. -/
theorem sum_card_le_card_of_decoder {Seed Witness Description : Type*}
    [Fintype Seed] [Fintype Description]
    (gap : Seed → Finset Witness) (decode : Description → Seed × Witness)
    (covers : ∀ seed witness, witness ∈ gap seed →
      ∃ code, decode code = (seed, witness)) :
    (∑ seed, (gap seed).card) ≤ Fintype.card Description := by
  classical
  let pairs := (Finset.univ : Finset Seed).sigma gap
  let outputs : Finset (Σ _ : Seed, Witness) :=
    Finset.univ.image (fun code : Description => ⟨(decode code).1, (decode code).2⟩)
  have hsubset : pairs ⊆ outputs := by
    rintro ⟨seed, witness⟩ hmem
    obtain ⟨code, hcode⟩ := covers seed witness (Finset.mem_sigma.mp hmem).2
    exact Finset.mem_image.mpr ⟨code, Finset.mem_univ _, by rw [hcode]⟩
  calc
    (∑ seed, (gap seed).card) = pairs.card := (Finset.card_sigma _ _).symm
    _ ≤ outputs.card := Finset.card_mono hsubset
    _ ≤ Fintype.card Description := by
      simpa only [Finset.card_univ] using (Finset.card_image_le : outputs.card ≤ _)

/-- Saving at least `s` bits bounds the mean number of discrepancy witnesses by `2⁻ˢ`. -/
theorem gap_average_le_of_decoder {seedBits witnessBits descriptionBits s : ℕ}
    (gap : (Fin seedBits → Bool) → Finset (Fin witnessBits → Bool))
    (decode : (Fin descriptionBits → Bool) → (Fin seedBits → Bool) × (Fin witnessBits → Bool))
    (covers : ∀ seed witness, witness ∈ gap seed →
      ∃ code, decode code = (seed, witness))
    (saving : descriptionBits + s ≤ seedBits) :
    (∑ seed, ((gap seed).card : ℝ)) / (2 : ℝ) ^ seedBits ≤ ((2 : ℝ) ^ s)⁻¹ := by
  have hcount := sum_card_le_card_of_decoder gap decode covers
  rw [card_binary_functions] at hcount
  have hcast : (∑ seed, ((gap seed).card : ℝ)) ≤ (2 : ℝ) ^ descriptionBits := by
    exact_mod_cast hcount
  have hpower : (2 : ℝ) ^ descriptionBits * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ seedBits := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) saving
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ seedBits)).mpr
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ s)).mpr
    ((mul_le_mul_of_nonneg_right hcast (by positivity)).trans hpower)

end CubeCovers
