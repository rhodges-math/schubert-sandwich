import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.Schedule
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Vector

/-! # Exact initialized child packets for the first merge -/

namespace RelativizedClasses

open PolynomialSystems Polynomial
open scoped Polynomial

private theorem leafCode_active {A : Type*} (code : A → Fin 2 → Bool) (v : Fin 1 → A) (b : Fin 3) :
    signMergeActivePayload (recoveryVectorCode code) v b =
      signMergeActivePayload code (v 0) b := by
  fin_cases b <;> rfl

/-- Use the same stored row format for the leaves and for subsequent merge levels. -/
theorem recoveryLeafSchedule_packed {R : Type*} [CommRing R]
    {source : LayerSchedule} {q D levels slots m wordStart t bound : ℕ}
    (input : Fin source.literalCount → Bool) (f : R →+* ℝ) (p : R[X]) (tests : Fin m → R[X])
    (h : 3 + 1 ≤ 2 ^ q) (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (hRoots : (p.map f).roots.toFinset.card ≤ 2 ^ bound) (hBits : (3 + bound) * 3 + 1 < 2 ^ q)
    (hWords : ∀ (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)),
      source.contents input source.depth (wordStart + (j.val * 2 ^ q + bit.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests q t j) bit)
    (leaf : Fin (2 ^ levels)) :
    let S := recoveryLeafSchedule source q D levels slots m wordStart
    let T := recoveryLeafTable (fun x : (p.map f).roots.toFinset => recoveryLeafSampleSign f
      tests leaf.val x.val)
    RecoveryChildPacked (S.contents input S.depth) (leaf.val * recoveryLeafPacketWidth slots) slots
      T.pattern T.query := by
  intro S T
  constructor
  · intro r b
    have hRead := recoveryLeafSchedule_pattern (levels := levels) (slots := slots)
      input f p tests h hSize hRoots hBits hWords leaf r b
    have hCode (v : Fin 1 → SignType) :
        signMergeActivePayload (recoveryVectorCode recoverySignCode) v b = recoveryLeafPatternCode
          (v 0) b :=
      leafCode_active recoverySignCode v b
    simpa only [Nat.add_assoc, hCode, recoveryLeafTablePatternBit] using hRead
  · intro r b
    have hRead := recoveryLeafSchedule_query (levels := levels) (slots := slots)
      input f p tests h hSize hRoots hBits hWords leaf r b
    have hCode (v : Fin 1 → Fin 3) :
        signMergeActivePayload (recoveryVectorCode recoveryExponentCode) v b = recoveryLeafQueryCode
          (v 0) b :=
      leafCode_active recoveryExponentCode v b
    simpa only [Nat.add_assoc, hCode, recoveryLeafTableQueryBit] using hRead

end RelativizedClasses
