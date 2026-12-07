import SchubertSandwich.SchubertIntersections.AffineIncidence
import SchubertSandwich.SchubertIntersections.CellIncidenceTopology
import SchubertSandwich.SchubertIntersections.UpperCoordinates

/-!
# Open affine coordinates of the cell incidence

Reading upper entries embeds the Borel subgroup as its determinant open.
Products and the sum-index coordinate homeomorphism then identify the full
cell-incidence coordinate space with an open subset of complex affine space.
-/

noncomputable section

namespace SchubertIntersections

/-- The five unrestricted affine coordinate factors of cell incidence. -/
abbrev AffineCellIncidenceProduct {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  (CellIndex u → ℂ) × (CellIndex v → ℂ) × (CellIndex w → ℂ) ×
    (UpperIndex n → ℂ) × (UpperIndex n → ℂ)

/-- The sum-index coordinate space is the product of its five affine coordinate factors. -/
def affineCellIncidenceProductHomeomorph {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    (CellIncidenceIndex u v w → ℂ) ≃ₜ AffineCellIncidenceProduct u v w where
  toFun a := (fun p => a (.inl p), fun p => a (.inr (.inl p)),
    fun p => a (.inr (.inr (.inl p))), fun p => a (.inr (.inr (.inr (.inl p)))),
    fun p => a (.inr (.inr (.inr (.inr p)))))
  invFun c := Sum.elim c.1 (Sum.elim c.2.1
    (Sum.elim c.2.2.1 (Sum.elim c.2.2.2.1 c.2.2.2.2)))
  left_inv a := by
    funext i
    rcases i with p | p | p | p | p <;> rfl
  right_inv c := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun p => continuous_apply (Sum.inl p : CellIncidenceIndex u v w)
    · apply Continuous.prodMk
      · exact continuous_pi fun p => continuous_apply
          (Sum.inr (Sum.inl p) : CellIncidenceIndex u v w)
      · apply Continuous.prodMk
        · exact continuous_pi fun p => continuous_apply
            (Sum.inr (Sum.inr (Sum.inl p)) : CellIncidenceIndex u v w)
        · apply Continuous.prodMk
          · exact continuous_pi fun p => continuous_apply
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) : CellIncidenceIndex u v w)
          · exact continuous_pi fun p => continuous_apply
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) : CellIncidenceIndex u v w)
  continuous_invFun := by
    apply continuous_pi
    intro i
    rcases i with p | p | p | p | p
    · exact (continuous_apply p).comp continuous_fst
    · exact (continuous_apply p).comp continuous_snd.fst
    · exact (continuous_apply p).comp continuous_snd.snd.fst
    · exact (continuous_apply p).comp continuous_snd.snd.snd.fst
    · exact (continuous_apply p).comp continuous_snd.snd.snd.snd

/-- The exact scalar cell/Borel coordinates form an open affine embedding. -/
theorem cellIncidenceAffineCoordinates.isOpenEmbedding {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) :
    Topology.IsOpenEmbedding (cellIncidenceAffineCoordinates (u := u) (v := v) (w := w)) := by
  let r : UpperUnits n ℂ → UpperIndex n → ℂ :=
    fun b p => (b.val : Matrix (Fin n) (Fin n) ℂ) p.val.1 p.val.2
  have hr : Topology.IsOpenEmbedding r :=
    (isOpen_upperCoordinateDomain n).isOpenEmbedding_subtypeVal.comp
      (upperCoordinatesHomeomorph n).symm.isOpenEmbedding
  let p : CellIncidenceProduct u v w → AffineCellIncidenceProduct u v w :=
    Prod.map id (Prod.map id (Prod.map id (Prod.map r r)))
  have hp : Topology.IsOpenEmbedding p :=
    Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.id.prodMap
      (Topology.IsOpenEmbedding.id.prodMap (hr.prodMap hr)))
  have h := (affineCellIncidenceProductHomeomorph u v w).symm.isOpenEmbedding.comp
    (hp.comp (cellIncidenceProductHomeomorph u v w).isOpenEmbedding)
  have heq : ((affineCellIncidenceProductHomeomorph u v w).symm ∘ p ∘
      cellIncidenceProductHomeomorph u v w) = cellIncidenceAffineCoordinates := by
    funext c
    rfl
  exact heq ▸ h

end SchubertIntersections
