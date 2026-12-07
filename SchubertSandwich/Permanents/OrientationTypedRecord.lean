import SchubertSandwich.Permanents.OrientationGraphRead
import SchubertSandwich.Permanents.OrientationRecordSpec
import SchubertSandwich.Permanents.OrientationSubdivision

/-! # Comparing a serialized subdivision to its finite graph -/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT Encodings
open scoped Classical

/-- The exact finite graph and the emitted record have the same sizes, endpoints and targets. -/
theorem subdivisionRecord_readback (n : ℕ) (f : CNF) (hwidth : CNFInWidth n f) (s : ℕ)
    (hbounded : ∀ v, (cnfClauseSystem n f hwidth).orientationTargets s v ≤ 2) :
    let system := cnfClauseSystem n f hwidth
    let V := system.OrientationVertex s ⊕ system.OrientationEdge s
    let E := system.OrientationEdge s × Bool
    let ends := subdivisionEndpoints (system.orientationEndpoints s)
    let b := subdivisionTarget (system.orientationTargets s)
    let wire := pair (boundedCNFCode n f) (List.replicate s true)
    let code := subdividedOrientationCode wire
    let left := pairFst code
    let right := pairFst (pairSnd code)
    let targets := pairSnd (pairSnd code)
    (pairFst left).length = Nat.card E ∧ (pairFst right).length = Nat.card E ∧
    (pairFst targets).length = Nat.card V ∧
    ∃ (vIndex : V ≃ Fin (Nat.card V)) (eIndex : E ≃ Fin (Nat.card E)),
      (∀ edge,
        naturalRecordAt (Nat.card V) left (eIndex edge).val = (vIndex (ends edge).1).val ∧
        naturalRecordAt (Nat.card V) right (eIndex edge).val = (vIndex (ends edge).2).val) ∧
      ∀ vertex, naturalRecordAt 2 targets (vIndex vertex).val = b vertex := by
  dsimp only
  let system := cnfClauseSystem n f hwidth
  let wire := pair (boundedCNFCode n f) (List.replicate s true)
  let old := orientationWireVertexEquiv n f s hwidth
  let edges := orientationWireEdgeEquiv n f s hwidth
  let vraw : system.OrientationVertex s ⊕ system.OrientationEdge s ≃
      Fin (subdividedWireVertices wire) := (old.sumCongr edges).trans finSumFinEquiv
  let eraw := orientationWireSubdivisionEdgeEquiv n f s hwidth
  have hv : subdividedWireVertices wire = Nat.card
      (system.OrientationVertex s ⊕ system.OrientationEdge s) :=
    ((Nat.card_congr vraw).trans (Nat.card_fin _)).symm
  have he : subdividedWireEdges wire = Nat.card (system.OrientationEdge s × Bool) :=
    ((Nat.card_congr eraw).trans (Nat.card_fin _)).symm
  obtain ⟨hlen₁, hlen₂, hlen₃, hentries, htargets⟩ := subdividedOrientationCode_fields wire
  refine ⟨hlen₁.trans he, hlen₂.trans he, hlen₃.trans hv,
    vraw.trans (finCongr hv), eraw.trans (finCongr he), ?_, ?_⟩
  · rintro ⟨edge, side⟩
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    rw [← hv]
    have hcodec := hentries (eraw (edge, side)).val (eraw (edge, side)).isLt
    rw [subdividedWireOldEndpoint_code n f s hwidth edge side,
      subdividedWireNewEndpoint_code n f s hwidth edge side] at hcodec
    refine ⟨hcodec.1.trans (min_eq_left ?_), hcodec.2.trans (min_eq_left ?_)⟩
    · let vertex := if side then (system.orientationEndpoints s edge).2
        else (system.orientationEndpoints s edge).1
      change (old vertex).val ≤ orientationWireVertices wire + orientationWireEdges wire
      exact (old vertex).isLt.le.trans (Nat.le_add_right _ _)
    · change orientationWireVertices wire + (edges edge).val ≤
        orientationWireVertices wire + orientationWireEdges wire
      exact Nat.add_le_add_left (edges edge).isLt.le _
  · intro vertex
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    have hcodec := htargets (vraw vertex).val (vraw vertex).isLt
    rcases vertex with v | e
    · have hval : (vraw (.inl v)).val = (old v).val := rfl
      rw [hval, subdividedWireTarget, ite_eq_left (old v).isLt,
        orientationWireTarget_readback n f s hwidth v] at hcodec
      rw [hval]
      exact hcodec.trans (min_eq_left (hbounded v))
    · have hval : (vraw (.inr e)).val = orientationWireVertices wire + (edges e).val := rfl
      rw [hval, subdividedWireTarget, ite_eq_right (by omega :
        ¬orientationWireVertices wire + (edges e).val < orientationWireVertices wire)] at hcodec
      rw [hval]
      exact hcodec

end Permanents
