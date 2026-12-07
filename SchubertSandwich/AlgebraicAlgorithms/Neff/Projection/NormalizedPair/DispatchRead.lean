import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.Dispatch
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.TagsRead

/-! # Raw-degree selection, preservation of the source polynomial, and transfer of all tags -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem normalizedRawMask_parts {q : ℕ} (input : Fin (2 ^ q * 2 ^ q) → Bool) :
    let F := neffNormalizedRawMask q
    let D := parallelDegreeMask q
    (∀ i : Fin (2 ^ q), F.contents input F.depth i.val = D.circuit.eval input i) ∧
      (∀ i : Fin (2 ^ q * 2 ^ q), F.contents input F.depth (D.width + i.val) = input i) := by
  intro F D
  let A := bitSource (2 ^ q * 2 ^ q)
  let n := 2 ^ q * 2 ^ q
  have h := LayerSchedule.routeCarryAlong_contents A D n .copy .copy input
  change F.contents input F.depth = _ at h
  have hArgs : (fun j : Fin n => (AddressedGate.copy j.val).eval (A.contents input A.depth))
    = input :=
    funext (bitSource_contents input)
  rw [hArgs] at h
  constructor
  · intro i
    rw [h, D.carryAlong_core _ _ (i.isLt.trans_le D.resultCount_le), D.eval_eq_contents]
  · intro i
    rw [h]
    exact D.carryAlong_retained _ _ le_rfl i

/-- An independent arm reads the entire original dense coefficient row. -/
theorem neffNormalizedCoordinateLoad_contents {q : ℕ} (worker : LayerSchedule)
    (hLiteral : worker.literalCount = 2 ^ q * 2 ^ q) (input : Fin (2 ^ q * 2 ^ q) → Bool) :
    let F := neffNormalizedRawMask q
    let S := neffNormalizedCoordinateLoad q worker
    let args := fun j : Fin F.width => F.contents input F.depth j.val
    S.contents args S.depth = worker.contents (input ∘ Fin.cast hLiteral) worker.depth := by
  intro F S args
  let base := (parallelDegreeMask q).width
  let A := bitSource F.width
  let route := fun j => AddressedGate.copy (base + j)
  have h := LayerSchedule.routeInto_contents A worker route args
  change S.contents args S.depth = _ at h
  have loaded : (fun j : Fin worker.literalCount => (route j.val).eval (A.contents args A.depth)) =
      input ∘ Fin.cast hLiteral := by
    funext j
    let k := j.cast hLiteral
    have hWidth : base + j.val < F.width := by
      have hi : j.val < 2 ^ q * 2 ^ q := hLiteral ▸ j.isLt
      exact (Nat.add_lt_add_left hi _).trans_le (le_max_right _ _)
    let i : Fin F.width := ⟨base + j.val, hWidth⟩
    change A.contents args A.depth i.val = input k
    exact (bitSource_contents args i).trans ((normalizedRawMask_parts input).2 k)
  rwa [loaded] at h

/-- The unique raw-degree flag selects that fixed-degree arm's whole tagged record. -/
theorem neffNormalizeDispatch_selected {q workspace clock : ℕ} {p : Polynomial ℤ}
    (hp : p ≠ 0) (hFit : signedWordFits (2 ^ q) p.leadingCoeff) (hDeg : p.natDegree < 2 ^ q)
    (worker : ℕ → LayerSchedule)
    (hResources : ∀ i : Fin (2 ^ q),
      let A := neffMaskedLayerArm (neffNormalizedRawMask q).width (neffNormalizedCoordinatePayload
        q)
        (neffNormalizedCoordinateArm q i.val (worker i.val)) (.copy i.val)
      A.width ≤ workspace ∧ A.depth ≤ clock)
    (i : Fin (neffNormalizedCoordinatePayload q)) :
    let S := neffNormalizedCoordinateDispatch q workspace clock worker
    let F := neffNormalizedRawMask q
    let T := neffNormalizedCoordinateArm q p.natDegree (worker p.natDegree)
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    S.contents input S.depth i.val = T.contents (fun j => F.contents input F.depth j.val)
      T.depth i.val := by
  intro S F T input
  let chosen : Fin (2 ^ q) := ⟨p.natDegree, hDeg⟩
  have hAccept (slot : Fin (2 ^ q)) : (AddressedGate.copy slot.val).eval (F.contents input
    F.depth) =
      decide (slot = chosen) := by
    change F.contents input F.depth slot.val = _
    rw [(normalizedRawMask_parts input).1 slot, parallelIntegerDegreeMask_eval hp hFit hDeg]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.ext_iff, chosen]
  let arm := fun k => neffNormalizedCoordinateArm q k (worker k)
  have h := neffLayerDispatch_eval (S := F) (e := q) (payload := neffNormalizedCoordinatePayload q)
    (workspace := workspace) (clock := clock)
    arm AddressedGate.copy input chosen hAccept (fun j => neffNormalizedCoordinateArm_resultCount
      q j.val _)
    (fun j => (hResources j).1) (fun j => (hResources j).2) i
  exact (S.eval_eq_contents input i).symm.trans h

/-- Exact local reads transfer across any matching physical prefix. -/
theorem NeffNormalizedCoordinateReads.transfer {q : ℕ} {p : Polynomial ℤ} {first next : ℕ → Bool}
    (h : NeffNormalizedCoordinateReads p q first)
    (hCopy : ∀ i : Fin (neffNormalizedCoordinatePayload q), next i.val = first i.val) :
    NeffNormalizedCoordinateReads p q next := by
  let n := 2 ^ q
  let w := n * n
  have copy (base : ℕ) (bit : Fin n) (hBound : base + n ≤ neffNormalizedCoordinatePayload q) :
      next (base + bit.val) = first (base + bit.val) :=
    hCopy ⟨_, (Nat.add_lt_add_left bit.isLt _).trans_le hBound⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro bit
    have hBase : w + n + n ≤ neffNormalizedCoordinatePayload q := by
      change w + n + n ≤ w + 3 * n
      omega
    exact (copy (w + n) bit hBase).trans (h.degree.1 bit)
  · intro bit
    have hBase : w + 2 * n + n ≤ neffNormalizedCoordinatePayload q := by
      change w + 2 * n + n ≤ w + 3 * n
      omega
    exact (copy (w + 2 * n) bit hBase).trans (h.degree.2 bit)
  · intro i
    let j := i.castLE (show w ≤ neffNormalizedCoordinatePayload q from Nat.le_add_right _ _)
    exact (hCopy j).trans (h.numerator i)
  · intro bit
    have hBase : w + n ≤ neffNormalizedCoordinatePayload q := by
      change w + n ≤ w + 3 * n
      omega
    exact (copy w bit hBase).trans (h.denominator bit)

end RelativizedClasses
