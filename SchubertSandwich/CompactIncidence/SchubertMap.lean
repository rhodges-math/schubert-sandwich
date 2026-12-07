import SchubertSandwich.CompactIncidence.SchubertData
import SchubertSandwich.CompactIncidence.TargetSmoothness
import SchubertSandwich.CompactIncidence.CoordinateReindex

/-! # Canonical Schubert incidence in real coordinates

Balanced canonical words have exactly `2n²` source coordinates. The coordinate transport
uses the increasing equivalence of finite intervals, preserving the specified block order.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation
open scoped Matrix.Norms.Frobenius

/-- The canonical balanced source transport is a linear isometry in real sup coordinates. -/
def schubertSourceReindex {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    (Fin (2 * (n * n)) → ℝ) ≃ₗᵢ[ℝ] (Fin (schubertWords u v w).dimension → ℝ) :=
  coordinateReindex (finCongr (schubertWords_dimension u v w hbalanced))

/-- The source isometry preserves the prescribed increasing finite-coordinate order. -/
theorem schubertSourceReindex_apply {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ)
    (i : Fin (schubertWords u v w).dimension) :
    schubertSourceReindex u v w hbalanced x i =
      x (finCongr (schubertWords_dimension u v w hbalanced) i) := rfl

/-- The radius block remains the natural prefix after the sole increasing
canonical source reindexing. -/
theorem schubertSource_radial_iff {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (k : Fin (2 * (n * n))) :
    (∃ i : Fin (schubertWords u v w).size,
      finCongr (schubertWords_dimension u v w hbalanced)
        (sourceIndexEquiv (schubertWords u v w) (.inl i)) = k) ↔
      k.val < n * (n - 1) := by
  constructor
  · rintro ⟨i, rfl⟩
    change i.val < n * (n - 1)
    simpa only [← schubertWords_size u v w hbalanced] using i.isLt
  · intro hk
    let j := (finCongr (schubertWords_dimension u v w hbalanced)).symm k
    have hj : j.val < (schubertWords u v w).size := by
      change k.val < (schubertWords u v w).size
      rw [schubertWords_size u v w hbalanced]
      exact hk
    obtain ⟨i, hi⟩ := (sourceIndexEquiv_radial_iff (schubertWords u v w) j).mpr hj
    refine ⟨i, ?_⟩
    rw [hi]
    exact (finCongr (schubertWords_dimension u v w hbalanced)).apply_symm_apply k

/-- The prescribed compact Schubert incidence map on `2n²` real polar coordinates. -/
def schubertIncidence {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  incidenceMap (incidenceRho u) (schubertWords u v w)
    (schubertSourceReindex u v w hbalanced x)

/-- The canonical incidence map takes values in two unitary groups. -/
theorem schubertIncidence_mem_unitaryGroup {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ) :
    (schubertIncidence u v w hbalanced x).1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (schubertIncidence u v w hbalanced x).2 ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  incidenceMap_mem_unitaryGroup (incidenceRho_mem_unitaryGroup u) _ _

/-- The canonical Schubert incidence map is smooth on the full real polar-coordinate space. -/
theorem contDiff_schubertIncidence {n : ℕ} (k : WithTop ℕ∞)
    (u v w : Equiv.Perm (Fin n)) (hbalanced : length w = length u + length v) :
    ContDiff ℝ k (schubertIncidence u v w hbalanced) :=
  (contDiff_incidenceMap k (incidenceRho u) (schubertWords u v w)).comp
    (schubertSourceReindex u v w hbalanced).contDiff

/-- The real coordinate map of the canonical Schubert incidence. -/
def schubertCoords {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    (Fin (2 * (n * n)) → ℝ) → Fin (2 * (n * n)) → ℝ :=
  targetCoords ∘ schubertIncidence u v w hbalanced

/-- The canonical Schubert coordinate map is smooth on the full real source space. -/
theorem contDiff_schubertCoords {n : ℕ} (k : WithTop ℕ∞)
    (u v w : Equiv.Perm (Fin n)) (hbalanced : length w = length u + length v) :
    ContDiff ℝ k (schubertCoords u v w hbalanced) :=
  (contDiff_targetCoords k).comp (contDiff_schubertIncidence k u v w hbalanced)

/-- The branch marker for the canonical Schubert source coordinates. -/
def schubertBranchMarker {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ) : ℝ :=
  squaredIdentityDistance (schubertIncidence u v w hbalanced x).1 +
    squaredIdentityDistance (schubertIncidence u v w hbalanced x).2

/-- The canonical branch marker is smooth on the full real source space. -/
theorem contDiff_schubertBranchMarker {n : ℕ} (k : WithTop ℕ∞)
    (u v w : Equiv.Perm (Fin n)) (hbalanced : length w = length u + length v) :
    ContDiff ℝ k (schubertBranchMarker u v w hbalanced) := by
  have hW := contDiff_schubertIncidence k u v w hbalanced
  exact ((contDiff_squaredIdentityDistance k).comp hW.fst).add
    ((contDiff_squaredIdentityDistance k).comp hW.snd)

end CompactIncidence
