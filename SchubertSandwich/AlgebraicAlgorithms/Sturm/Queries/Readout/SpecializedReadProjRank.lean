import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadProjGuards
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadFactors

/-! # The addressed pivot-bank masks select the exact Sturm degree list -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- The Boolean input to the rank schedule reads only the previous row's pivot flags. -/
def sturmProjectedPivotFlags {q : ℕ} (base m : ℕ) (C : SturmEndpointColumns) (read : ℕ → Bool)
    (j : Fin (2 ^ q)) : Bool :=
  (sturmProjectionPivotRoute q base m C j.val).eval read

/-- Ranking the projected pivot flags at the true degrees recovers the Sturm sequence's degree
list. -/
theorem sturmProjectedPivotFlags_spec {R : Type*} [CommRing R] (f : R →+* ℝ) (a b
    : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    {q base : ℕ} (C : SturmEndpointColumns) (read : ℕ → Bool)
    (h : SturmEndpointSignReads f a b (a.specialize f).natDegree (b.specialize f).natDegree
      (2 ^ q) C read base) (hCap : (a.specialize f).natDegree < 2 ^ q) :
    sturmRankDegrees (sturmProjectedPivotFlags (q := q) base (a.specialize f).natDegree C read) =
      sturmDegreeList (a.specialize f) (b.specialize f) := by
  let p := a.specialize f
  let r := b.specialize f
  let test := fun j => (evaluationSign (f (a.pivotTest b p.natDegree r.natDegree j))).isSome
  have hEq : sturmProjectedPivotFlags (q := q) base p.natDegree C read =
      fun j => if j.rev.val ≤ p.natDegree then test j.rev.val else false := by
    funext j
    change (if j.rev.val ≤ p.natDegree then sturmProjectionSignRoute base (C.pivot j.rev.val) 0
      else .constant false).eval read = _
    by_cases hj : j.rev.val ≤ p.natDegree
    · rw [ite_eq_left hj, ite_eq_left hj, (h.pivot j.rev).present]
      unfold test
      rw [← sturmOptionalSign_evaluation]
      cases SignType.sign (f (a.pivotTest b p.natDegree r.natDegree j.rev.val)) <;> rfl
    · rw [ite_eq_right hj, ite_eq_right hj, AddressedGate.eval]
  rw [hEq]
  exact sturmRankDegrees_spec f a b ha hb hCap

/-- The rank circuit consumes the explicit flags of the addressed pivot router. -/
theorem sturmProjectionPivotRanks_eval {S : LayerSchedule} {q base m : ℕ} (C : SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (rank j : Fin (2 ^ q)) :
    let T := sturmProjectionPivotRanks S q base m C
    let flags := sturmProjectedPivotFlags (q := q) base m C (S.contents input S.depth)
    T.circuit.eval input ⟨rank.val * 2 ^ q + j.val, block_address_lt rank j⟩ =
      (rankMatchingSchedule q).circuit.eval flags ⟨rank.val * 2 ^ q + j.val, block_address_lt
        rank j⟩ := by
  intro T flags
  unfold T sturmProjectionPivotRanks
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    ← LayerSchedule.eval_eq_contents]
  rfl

end RelativizedClasses
