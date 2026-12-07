import SchubertSandwich.CompactIncidence.SchubertMap
import SchubertSandwich.CompactIncidence.BranchTrace
import SchubertSandwich.RationalRotations.JetLinear

/-!
# Exact coordinate and trace formulas for canonical Schubert jets

Linear target projection and the global unitary trace identity transport every value,
first derivative and mixed second derivative from the sole canonical matrix incidence map.
-/

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- Every selected real-coordinate jet is the target projection of the matrix jet. -/
theorem jetComponent_schubertCoords {n : ℕ} {ι : Type*} (u v w : Equiv.Perm (Fin n))
    (hb : Schubert.FinPermutation.length w =
      Schubert.FinPermutation.length u + Schubert.FinPermutation.length v)
    (directions : ι → Fin (2 * (n * n)) → ℝ) (x : Fin (2 * (n * n)) → ℝ)
    (order : Fin 3) (i j : ι) :
    jetComponent (secondJet directions (schubertCoords u v w hb) x) order i j =
      targetCoords (jetComponent (secondJet directions (schubertIncidence u v w hb) x)
        order i j) := by
  have hW := contDiff_schubertIncidence 2 u v w hb
  have hjet := secondJet_linear_comp directions targetCoordsCLM
    (hW.differentiable (by norm_num))
    ((hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  change jetComponent (secondJet directions
    (fun y => targetCoordsCLM (schubertIncidence u v w hb y)) x) order i j = _
  have hc := congrArg (fun J => jetComponent J order i j) hjet
  exact hc.trans ((jetComponent_map _ _ _ _ _).trans (targetCoordsCLM_apply _))

/-- Canonical matrix entry selection commutes with every selected incidence jet component. -/
theorem jetComponent_schubertIncidence_entry {n : ℕ} {ι : Type*}
    (u v w : Equiv.Perm (Fin n))
    (hb : Schubert.FinPermutation.length w =
      Schubert.FinPermutation.length u + Schubert.FinPermutation.length v)
    (directions : ι → Fin (2 * (n * n)) → ℝ) (x : Fin (2 * (n * n)) → ℝ)
    (third : Bool) (a b : Fin n) (order : Fin 3) (i j : ι) :
    jetComponent (secondJet directions (fun y =>
      (if third then (schubertIncidence u v w hb y).2 else
        (schubertIncidence u v w hb y).1) a b) x) order i j =
      (if third then
        (jetComponent (secondJet directions (schubertIncidence u v w hb) x) order i j).2
      else (jetComponent (secondJet directions (schubertIncidence u v w hb) x) order i j).1)
        a b := by
  let proj := if third then ContinuousLinearMap.snd ℝ
    (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) else
    ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)
  let L := (matrixEntryCLM a b).comp proj
  have hfun : (fun y => (if third then (schubertIncidence u v w hb y).2 else
      (schubertIncidence u v w hb y).1) a b) = fun y => L (schubertIncidence u v w hb y) := by
    cases third <;> rfl
  have hW := contDiff_schubertIncidence 2 u v w hb
  rw [hfun]
  have hjet := secondJet_linear_comp directions L
    (hW.differentiable (by norm_num))
    ((hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hc := (congrArg (fun J => jetComponent J order i j) hjet).trans
    (jetComponent_map _ _ _ _ _)
  exact hc.trans (by cases third <;> rfl)

/-- The canonical marker value is the global affine trace formula, including rank zero. -/
theorem schubertBranchMarker_eq_realTrace {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : Schubert.FinPermutation.length w =
      Schubert.FinPermutation.length u + Schubert.FinPermutation.length v)
    (x : Fin (2 * (n * n)) → ℝ) :
    schubertBranchMarker u v w hb x =
      (4 * n : ℝ) - 2 * realTraceCLM (schubertIncidence u v w hb x).1 -
        2 * realTraceCLM (schubertIncidence u v w hb x).2 := by
  have hu := schubertIncidence_mem_unitaryGroup u v w hb x
  change squaredIdentityDistance (schubertIncidence u v w hb x).1 +
    squaredIdentityDistance (schubertIncidence u v w hb x).2 = _
  rw [squaredIdentityDistance_unitary_trace hu.1, squaredIdentityDistance_unitary_trace hu.2]
  ring

/-- The selected marker jet is the same two trace sums, with its constant only at value order. -/
theorem jetComponent_schubertBranchMarker {n : ℕ} {ι : Type*}
    (u v w : Equiv.Perm (Fin n))
    (hb : Schubert.FinPermutation.length w =
      Schubert.FinPermutation.length u + Schubert.FinPermutation.length v)
    (directions : ι → Fin (2 * (n * n)) → ℝ) (x : Fin (2 * (n * n)) → ℝ)
    (order : Fin 3) (i j : ι) :
    jetComponent (secondJet directions (schubertBranchMarker u v w hb) x) order i j =
      (if order.val = 0 then (4 * n : ℝ) else 0) -
        2 * realTraceCLM
          (jetComponent (secondJet directions (schubertIncidence u v w hb) x) order i j).1 -
        2 * realTraceCLM
          (jetComponent (secondJet directions (schubertIncidence u v w hb) x) order i j).2 := by
  let L : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℝ :=
    (-2 : ℝ) • (realTraceCLM.comp (ContinuousLinearMap.fst ℝ _ _)) -
      (2 : ℝ) • (realTraceCLM.comp (ContinuousLinearMap.snd ℝ _ _))
  have hL (M : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
      L M = -(2 * realTraceCLM M.1) - 2 * realTraceCLM M.2 := by
    change (-2 : ℝ) * realTraceCLM M.1 - 2 * realTraceCLM M.2 = _
    ring
  have hfun : schubertBranchMarker u v w hb =
      fun y => L (schubertIncidence u v w hb y) + (4 * n : ℝ) := by
    funext y
    rw [schubertBranchMarker_eq_realTrace, hL]
    ring
  have hW := contDiff_schubertIncidence 2 u v w hb
  have hjet := secondJet_linear_comp directions L
    (hW.differentiable (by norm_num))
    ((hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [hfun, jetComponent_secondJet_add_const]
  have hc := (congrArg (fun J => jetComponent J order i j) hjet).trans
    (jetComponent_map _ _ _ _ _)
  have heq := hc.trans (hL _)
  exact (congrArg (fun r : ℝ => r + if order.val = 0 then (4 * n : ℝ) else 0) heq).trans
    (by ring)

end CompactIncidence
