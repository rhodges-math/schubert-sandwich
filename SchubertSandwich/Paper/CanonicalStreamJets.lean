import SchubertSandwich.Paper.StreamIncidenceJets
import SchubertSandwich.CompactIncidence.SchubertMap
import SchubertSandwich.RationalRotations.JetLinear

/-! # Canonical incidence entries and parsed stream jets

The prescribed increasing source isometry transports the proved raw-word
stream identity to the canonical 2n² source. Coordinate directions follow
the inverse source index equivalence, preserving all first and second entries.
-/

namespace Sandwich

open Encodings CompactIncidence RationalRotations Schubert.FinPermutation
open scoped Matrix.Norms.Frobenius

/-- The first canonical incidence matrix is the parsed stream product
at its prescribed source point and reversed-permutation row. -/
theorem canonical_first_stream_entry (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (x : Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (i j : Fin (inputDimension z)) :
    (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).1 i j =
      inputStreamProduct false z h
        (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x)
        (Fin.revPerm (inputPermutation 0 z h i)) j :=
  incidence_first_stream_entry z h (inputPermutation 0 z h) _ i j

/-- The second canonical incidence matrix is the other parsed stream
at the same canonical source transport and reversed-permutation row. -/
theorem canonical_second_stream_entry (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (x : Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (i j : Fin (inputDimension z)) :
    (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).2 i j =
      inputStreamProduct true z h
        (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x)
        (Fin.revPerm (inputPermutation 0 z h i)) j :=
  incidence_second_stream_entry z h (inputPermutation 0 z h) _ i j

/-- First-matrix scalar jets transport through the sole canonical source isometry. -/
theorem canonical_first_stream_jet {ι : Type*} (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z)
    (directions : ι → Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (x : Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (i j : Fin (inputDimension z)) :
    secondJet directions (fun y =>
      (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).1 i j) x =
    secondJet (fun k => schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) (directions k))
      (fun y => inputStreamProduct false z h y (Fin.revPerm (inputPermutation 0 z h i)) j)
      (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x) := by
  let L := (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
    (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
      ).toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun y =>
      (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).1 i j) =
      (fun y => inputStreamProduct false z h (L y)
        (Fin.revPerm (inputPermutation 0 z h i)) j) :=
    funext (fun y => canonical_first_stream_entry z h hb y i j)
  have hf := contDiff_matrix_iff.mp (contDiff_inputStreamProduct 2 false z h)
    (Fin.revPerm (inputPermutation 0 z h i)) j
  rw [hfun]
  exact secondJet_comp_linear directions L (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x

/-- Second-matrix scalar jets use the identical canonical source direction transport. -/
theorem canonical_second_stream_jet {ι : Type*} (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z)
    (directions : ι → Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (x : Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (i j : Fin (inputDimension z)) :
    secondJet directions (fun y =>
      (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).2 i j) x =
    secondJet (fun k => schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) (directions k))
      (fun y => inputStreamProduct true z h y (Fin.revPerm (inputPermutation 0 z h i)) j)
      (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x) := by
  let L := (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
    (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
      ).toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun y =>
      (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).2 i j) =
      (fun y => inputStreamProduct true z h (L y)
        (Fin.revPerm (inputPermutation 0 z h i)) j) :=
    funext (fun y => canonical_second_stream_entry z h hb y i j)
  have hf := contDiff_matrix_iff.mp (contDiff_inputStreamProduct 2 true z h)
    (Fin.revPerm (inputPermutation 0 z h i)) j
  rw [hfun]
  exact secondJet_comp_linear directions L (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x

/-- Every canonical coordinate-basis component is the stream component at the
same natural coordinate indices, transported by the increasing finite equivalence. -/
theorem canonical_first_stream_component (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (x : Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (order : Fin 3) (u v : Fin (2 * (inputDimension z * inputDimension z)))
    (i j : Fin (inputDimension z)) :
    jetComponent (secondJet
      (fun k : Fin (2 * (inputDimension z * inputDimension z)) => Pi.single k 1) (fun y =>
      (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).1 i j) x) order u v =
    jetComponent (secondJet (fun k : Fin (inputWords z h).dimension => Pi.single k 1)
      (fun y => inputStreamProduct false z h y (Fin.revPerm (inputPermutation 0 z h i)) j)
      (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x)) order
      ((finCongr (inputWords_dimension z h hb)).symm u)
      ((finCongr (inputWords_dimension z h hb)).symm v) := by
  rw [canonical_first_stream_jet z h hb]
  have hdirs : (fun k : Fin (2 * (inputDimension z * inputDimension z)) =>
      schubertSourceReindex (inputPermutation 0 z h)
      (inputPermutation 1 z h) (inputPermutation 2 z h)
      ((inputIsBalanced_iff z h).mp hb) (Pi.single k 1)) =
      fun k => Pi.single ((finCongr (inputWords_dimension z h hb)).symm k) 1 := by
    funext k
    exact coordinateReindex_single (finCongr (inputWords_dimension z h hb)) k 1
  rw [hdirs]
  exact jetComponent_secondJet_reindex
    (fun k : Fin (inputWords z h).dimension => Pi.single k (1 : ℝ)) _ _
    (finCongr (inputWords_dimension z h hb)).symm order u v

/-- The second canonical matrix has the same exact basis-component transport. -/
theorem canonical_second_stream_component (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (x : Fin (2 * (inputDimension z * inputDimension z)) → ℝ)
    (order : Fin 3) (u v : Fin (2 * (inputDimension z * inputDimension z)))
    (i j : Fin (inputDimension z)) :
    jetComponent (secondJet
      (fun k : Fin (2 * (inputDimension z * inputDimension z)) => Pi.single k 1) (fun y =>
      (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).2 i j) x) order u v =
    jetComponent (secondJet (fun k : Fin (inputWords z h).dimension => Pi.single k 1)
      (fun y => inputStreamProduct true z h y (Fin.revPerm (inputPermutation 0 z h i)) j)
      (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x)) order
      ((finCongr (inputWords_dimension z h hb)).symm u)
      ((finCongr (inputWords_dimension z h hb)).symm v) := by
  rw [canonical_second_stream_jet z h hb]
  have hdirs : (fun k : Fin (2 * (inputDimension z * inputDimension z)) =>
      schubertSourceReindex (inputPermutation 0 z h)
      (inputPermutation 1 z h) (inputPermutation 2 z h)
      ((inputIsBalanced_iff z h).mp hb) (Pi.single k 1)) =
      fun k => Pi.single ((finCongr (inputWords_dimension z h hb)).symm k) 1 := by
    funext k
    exact coordinateReindex_single (finCongr (inputWords_dimension z h hb)) k 1
  rw [hdirs]
  exact jetComponent_secondJet_reindex
    (fun k : Fin (inputWords z h).dimension => Pi.single k (1 : ℝ)) _ _
    (finCongr (inputWords_dimension z h hb)).symm order u v

end Sandwich
