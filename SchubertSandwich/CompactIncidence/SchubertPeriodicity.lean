import SchubertSandwich.CompactIncidence.SchubertMap

/-! # Independent angular periods of canonical Schubert incidence

The specified increasing source reindexing preserves the radial block and
all rotation and terminal angle blocks. Every integer shift in those angles
therefore leaves both unitary targets unchanged.
-/

namespace CompactIncidence

open Schubert.FinPermutation

/-- Every integral angular shift, with all canonical radii fixed, preserves
the prescribed real-coordinate Schubert incidence map. -/
theorem schubertIncidence_add_integer_angles {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ)
    (m : Fin (2 * (n * n)) → ℤ)
    (hr : ∀ i, m (finCongr (schubertWords_dimension u v w hb)
      (sourceIndexEquiv (schubertWords u v w) (Sum.inl i))) = 0) :
    schubertIncidence u v w hb (fun i => x i + m i) = schubertIncidence u v w hb x := by
  exact incidenceMap_add_integer_angles (incidenceRho u) (schubertWords u v w)
    (schubertSourceReindex u v w hb x)
    (fun i => m (finCongr (schubertWords_dimension u v w hb) i)) hr

end CompactIncidence
