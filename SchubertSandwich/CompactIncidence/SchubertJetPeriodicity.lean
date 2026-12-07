import SchubertSandwich.CompactIncidence.SchubertPeriodicity
import SchubertSandwich.RationalRotations.JetCalculus

/-! # Periodic lifts of the Schubert value and derivative arrays

All constant angular integer shifts preserve the canonical incidence map.
The shared derivative-translation producer transports that equality to the
value and both directional derivative arrays of W, F and the branch marker.
-/

namespace CompactIncidence

open RationalRotations Schubert.FinPermutation
open scoped Matrix.Norms.Frobenius

/-- Every canonical angular integer shift preserves the complete second jets
of the incidence map, target coordinates and branch marker. -/
theorem schubertJets_add_integer_angles {n : ℕ} {ι : Type*}
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (directions : ι → Fin (2 * (n * n)) → ℝ) (x : Fin (2 * (n * n)) → ℝ)
    (m : Fin (2 * (n * n)) → ℤ)
    (hr : ∀ i, m (finCongr (schubertWords_dimension u v w hb)
      (sourceIndexEquiv (schubertWords u v w) (Sum.inl i))) = 0) :
    secondJet directions (schubertIncidence u v w hb) (fun i => x i + m i) =
        secondJet directions (schubertIncidence u v w hb) x ∧
      secondJet directions (schubertCoords u v w hb) (fun i => x i + m i) =
        secondJet directions (schubertCoords u v w hb) x ∧
      secondJet directions (schubertBranchMarker u v w hb) (fun i => x i + m i) =
        secondJet directions (schubertBranchMarker u v w hb) x := by
  let a : Fin (2 * (n * n)) → ℝ := fun i => m i
  have hW : Function.Periodic (schubertIncidence u v w hb) a :=
    fun y => schubertIncidence_add_integer_angles u v w hb y m hr
  have hF : Function.Periodic (schubertCoords u v w hb) a := hW.comp targetCoords
  have hp : Function.Periodic (schubertBranchMarker u v w hb) a :=
    hW.comp (fun M => squaredIdentityDistance M.1 + squaredIdentityDistance M.2)
  exact ⟨secondJet_periodic directions hW x, secondJet_periodic directions hF x,
    secondJet_periodic directions hp x⟩

end CompactIncidence
