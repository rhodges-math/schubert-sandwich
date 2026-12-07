import SchubertSandwich.Paper.InputStreamFactors
import SchubertSandwich.CompactIncidence.WordFactors
import SchubertSandwich.RationalRotations.ThreeBlockProduct

/-!
# Canonical word occurrences as exact factor locations

The source embedding supplies the two coordinates of each occurrence. This identifies the
typed internal factor language with the existing polar disk-word producer.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations
open scoped Matrix.Norms.Frobenius

/-- The exact factor location of an occurrence in an embedded canonical word. -/
def wordLocation {n d : ℕ} (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ Fin d) (q : Fin word.length) :
    RotationLocation n d :=
  .polar (word.get q) (e (Sum.inl q)) (e (Sum.inr q)) (by
    intro he
    have hs := e.injective he
    cases hs)

/-- Read a canonical occurrence's natural metadata without unfolding its source dimensions. -/
theorem wordRotationLocation_metadata {n : ℕ} (words : IncidenceWords n)
    (word : List (Fin (n - 1))) (o : Fin word.length ↪ Fin words.size)
    (q : Fin word.length) :
    let location := wordLocation word (rotationCoordinateEmbedding words o) q
    location.isPhase = false ∧ location.active = (word.get q).val ∧
      location.radial = (o q).val ∧ location.angular = words.size + (o q).val := by
  exact ⟨rfl, rfl, rotationCoordinateEmbedding_inl_val words o q,
    rotationCoordinateEmbedding_inr_val words o q⟩

/-- The location product is exactly the sole polar word matrix. -/
theorem wordLocation_prod {n d : ℕ} (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ Fin d) (y : Fin d → ℝ) :
    (List.ofFn fun q => (wordLocation word e q).matrix false y).prod =
      polarDiskWord word (fun q => y (e (Sum.inl q))) (fun q => y (e (Sum.inr q))) := by
  rfl

/-- Reversing the adjointed occurrence factors gives the adjoint of the word matrix. -/
theorem wordLocation_adjoint_prod {n d : ℕ} (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ Fin d) (y : Fin d → ℝ) :
    (List.ofFn fun q => star ((wordLocation word e q).matrix false y)).reverse.prod =
      star (polarDiskWord word (fun q => y (e (Sum.inl q)))
        (fun q => y (e (Sum.inr q)))) := by
  rw [List.ofFn_comp' (fun q => (wordLocation word e q).matrix false y) star,
    reverse_prod_star, wordLocation_prod]

private theorem getD_map_finVal {n : ℕ} (word : List (Fin n)) (q : Fin word.length) :
    (word.map Fin.val).getD q.val 0 = (word.get q).val := by
  rw [List.getD_eq_getElem (word.map Fin.val) 0
    (by simpa only [List.length_map] using q.isLt)]
  simp only [List.getElem_map, List.get_eq_getElem]

/-- The first computed label is the typed first-word label. -/
theorem inputWords_first_get_val (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).first.length) :
    inputWordLabel 0 q.val z = ((inputWords z h).first.get q).val := by
  exact (inputWords_first_label z h q.val
    (by rw [← inputWords_first_length z h]; exact q.isLt)).trans
      (getD_map_finVal (inputWords z h).first q)

/-- The second computed label is the typed second-word label. -/
theorem inputWords_second_get_val (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).second.length) :
    inputWordLabel 1 q.val z = ((inputWords z h).second.get q).val := by
  exact (inputWords_second_label z h q.val
    (by rw [← inputWords_second_length z h]; exact q.isLt)).trans
      (getD_map_finVal (inputWords z h).second q)

/-- The third computed label is the typed third-word label. -/
theorem inputWords_third_get_val (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).third.length) :
    inputWordLabel 2 q.val z = ((inputWords z h).third.get q).val := by
  exact (inputWords_third_label z h q.val
    (by rw [← inputWords_third_length z h]; exact q.isLt)).trans
      (getD_map_finVal (inputWords z h).third q)

end Sandwich
