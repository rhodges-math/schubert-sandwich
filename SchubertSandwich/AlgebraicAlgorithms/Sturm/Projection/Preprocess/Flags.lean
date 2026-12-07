import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Route
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.SharedInputBank

/-! # Run every bounded preprocessing check in parallel -/

namespace RelativizedClasses

open PolynomialSystems

/-- Decode a wire into its key, check and candidate degree and route the corresponding mismatch
test. -/
def sturmPreprocessMismatchRoute (e base columnStart wire : ℕ) : AddressedGate :=
  let blockWidth := 2 ^ (3 + e)
  let slot := wire % blockWidth
  sturmPreprocessCheckMismatch e base columnStart (wire / blockWidth) (slot / 2 ^ e) (slot % 2 ^ e)

/-- Disjoin the check mismatches for each candidate preprocessing key in parallel. -/
abbrev sturmPreprocessMismatchBank (S : LayerSchedule) (e base columnStart : ℕ) : LayerSchedule :=
  S.routeInto ((balancedDisjunction (3 + e)).replicate (2 ^ sturmPreprocessKeyExponent e))
    (sturmPreprocessMismatchRoute e base columnStart)

/-- The preprocessing mask contains one bit per proposed record. -/
def sturmPreprocessFlags (S : LayerSchedule) (e base columnStart : ℕ) : LayerSchedule :=
  (sturmPreprocessMismatchBank S e base columnStart).routeInto
    (bitSource (2 ^ sturmPreprocessKeyExponent e)) (fun i => .neg (i * 2 ^ (3 + e)))

private theorem sturmPreprocessCheckBlock_size (e : ℕ) : 2 ^ (3 + e) = 8 * 2 ^ e := pow_add 2 3 e

private theorem sturmPreprocessMismatchBank_eval (S : LayerSchedule) (e base columnStart : ℕ)
    (input : Fin S.literalCount → Bool) (key : Fin (2 ^ sturmPreprocessKeyExponent e)) :
    let T := sturmPreprocessMismatchBank S e base columnStart
    let read := S.contents input S.depth
    T.contents input T.depth (key.val * 2 ^ (3 + e)) = decide
      (∃ check : Fin 8, ∃ j : Fin (2 ^ e),
        (sturmPreprocessCheckMismatch e base columnStart key.val check.val j.val).eval read
          = true) := by
  intro T read
  let V := balancedDisjunction (3 + e)
  let route := sturmPreprocessMismatchRoute e base columnStart
  let arguments := fun k : Fin (2 ^ sturmPreprocessKeyExponent e) => fun i : Fin V.literalCount =>
    (route (k.val * 2 ^ (3 + e) + i.val)).eval read
  have hArgs : (fun i : Fin (V.replicate (2 ^ sturmPreprocessKeyExponent e)).literalCount =>
      (route i.val).eval read) = V.packBlocks arguments := by
    funext i
    obtain ⟨k, j, hi⟩ := exists_block_address i
    simp only [LayerSchedule.packBlocks, hi, block_address_div k j, block_address_mod k j,
      dite_eq_left (show j.val < V.literalCount from j.isLt), arguments]
    rfl
  have hRoute := LayerSchedule.routeInto_contents S (V.replicate (2 ^ sturmPreprocessKeyExponent
    e)) route input
  change T.contents input T.depth = _ at hRoute
  rw [hArgs] at hRoute
  let z : Fin V.width := ⟨0, Nat.two_pow_pos _⟩
  refine (congrFun hRoute (key.val * V.width + z.val)).trans
    ((V.replicate_contents arguments V.depth key z).trans ((V.eval_eq_contents (arguments key)
      (0 : Fin 1)).symm.trans
      ((balancedDisjunction_eval (arguments key)).trans ?_)))
  have hRead (c : Fin 8) (j : Fin (2 ^ e)) :
      let i : Fin V.literalCount := ⟨c.val * 2 ^ e + j.val, sturmPreprocessCheckBlock_size e ▸
        block_address_lt c j⟩
      arguments key i = (sturmPreprocessCheckMismatch e base columnStart key.val c.val
        j.val).eval read := by
    intro i
    have hd : (key.val * 2 ^ (3 + e) + i.val) / 2 ^ (3 + e) = key.val := block_address_div key i
    have hm : (key.val * 2 ^ (3 + e) + i.val) % 2 ^ (3 + e) = i.val := block_address_mod key i
    have hc : i.val / 2 ^ e = c.val := block_address_div c j
    have hj : i.val % 2 ^ e = j.val := block_address_mod c j
    simp only [arguments, route, sturmPreprocessMismatchRoute, hd, hm, hc, hj]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i, he⟩
    let j := i.cast (sturmPreprocessCheckBlock_size e)
    obtain ⟨c, b, hb⟩ := exists_block_address j
    have hEq : i = ⟨c.val * 2 ^ e + b.val, sturmPreprocessCheckBlock_size e ▸ block_address_lt c b⟩
      := Fin.ext hb
    exact ⟨c, b, (hRead c b).symm.trans (hEq ▸ he)⟩
  · rintro ⟨c, j, h⟩
    exact ⟨⟨c.val * 2 ^ e + j.val, sturmPreprocessCheckBlock_size e ▸ block_address_lt c j⟩,
      (hRead c j).trans h⟩

/-- The flag at a key's address is its acceptance truth value on the read projected data. -/
theorem sturmPreprocessFlags_eval (S : LayerSchedule) {e : ℕ} (base columnStart : ℕ)
    (input : Fin S.literalCount → Bool) (key : SturmPreprocessKey e) :
    (sturmPreprocessFlags S e base columnStart).circuit.eval input (sturmPreprocessKeyAddress key) =
      @decide (SturmPreprocessAccept key (sturmPreprocessPresent base columnStart key (S.contents
        input S.depth)))
        (Classical.propDecidable _) := by
  classical
  let T := sturmPreprocessFlags S e base columnStart
  let K := sturmPreprocessMismatchBank S e base columnStart
  let i := sturmPreprocessKeyAddress key
  let read := S.contents input S.depth
  have hRoute := LayerSchedule.routeInto_contents K (bitSource (2 ^ sturmPreprocessKeyExponent e))
    (fun j => .neg (j * 2 ^ (3 + e))) input
  refine (T.eval_eq_contents input i).trans ((congrFun hRoute i.val).trans ((bitSource_contents
    _ i).trans ?_))
  rw [AddressedGate.eval, sturmPreprocessMismatchBank_eval S e base columnStart input i]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not, decide_eq_true_eq,
    sturmPreprocessAccept_iff_checks]
  constructor
  · intro hn check
    apply (sturmPreprocessCheckMismatch_spec base columnStart key read check).mp
    intro j
    change (sturmPreprocessCheckMismatch e base columnStart i.val check.val j.val).eval read = false
    cases ht : (sturmPreprocessCheckMismatch e base columnStart i.val check.val j.val).eval read
    · rfl
    · exact (hn ⟨check, j, ht⟩).elim
  · intro h
    rintro ⟨check, j, ht⟩
    have hz := (sturmPreprocessCheckMismatch_spec base columnStart key read check).mpr (h check) j
    exact Bool.false_ne_true (hz.symm.trans ht)

/-- Reading projection-site presence bits from the exact column signs supplies the column data for
the key checks. -/
theorem sturmPreprocessPresent_data {R : Type*} [CommRing R] (f : R →+* ℝ)
    (p g : Polynomial R) {e : ℕ} (base columnStart : ℕ) (key : SturmPreprocessKey e)
      (read : ℕ → Bool)
    (h : ∀ site : SturmProjectionSite (2 ^ e), SturmProjectionSignAt read base
      (columnStart + ((sturmProjectionSiteOrdinal (2 ^ e)).index site).val)
      (SignType.sign (f (sturmProjectionColumn p g site)))) :
    SturmPreprocessColumnData f p g key (sturmPreprocessPresent base columnStart key read) := by
  intro check j
  let site := sturmPreprocessCheckSite key check j
  let z := f (sturmProjectionColumn p g site)
  have hZ := (h site).2
  change (!read (sturmProjectionSignAddress base
    (columnStart + sturmPreprocessSiteAddress e (sturmPreprocessKeyAddress key).val check.val
      j.val) 1)) =
      (evaluationSign z).isSome
  rw [sturmPreprocessSiteAddress_index key check j, hZ]
  change (!decide (SignType.sign z = 0)) = (evaluationSign z).isSome
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not, sign_eq_zero_iff]
  by_cases hz : z = 0 <;> simp [evaluationSign, hz]

end RelativizedClasses
