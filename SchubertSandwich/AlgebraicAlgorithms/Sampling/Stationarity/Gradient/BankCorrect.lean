import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.Bank
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleFamilyInputAt

/-! # Exact coefficient contents of the stationarity gradient bank -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- The spatial coordinates occupy a contiguous interval in the radix variable order. -/
def stationaritySpatialCoordinate {cols vars : ℕ} (first : ℕ)
    (h : first + cols ≤ vars) (col : Fin cols) : Fin vars :=
  ⟨first + col.val, (Nat.add_lt_add_left col.isLt _).trans_le h⟩

private theorem radixDerivativeSchedule_fullPrefix {q vars base : ℕ}
    (hb : 1 < base) (hC : base ^ vars ≤ 2 ^ q)
    (p : MvPolynomial (Fin vars) ℤ) (hp : p.totalDegree < base) (i : Fin vars)
    (position : Fin (stationarityGradientPrefix q)) :
    (radixDerivativeSchedule q (base ^ vars) base (base ^ i.val)).circuit.eval
      (polynomialPrefixBits (radixWordPolynomial base p)) position =
      polynomialPrefixBits (radixWordPolynomial base (pderiv i p)) position := by
  obtain ⟨j, bit, he⟩ := exists_block_address position
  rw [show position = polynomialPrefixAddress j bit from Fin.ext he, polynomialPrefixBits_at]
  by_cases hj : j.val < base ^ vars
  · let j' : Fin (base ^ vars) := ⟨j.val, hj⟩
    have h := radixDerivativeSchedule_partial hb hC p hp i j' bit
    have hc : j'.castLE hC = j := Fin.ext rfl
    rw [hc] at h
    exact h
  · have hP : (radixWordPolynomial (q := q) base p).natDegree < 2 ^ q :=
      Polynomial.natDegree_map_le.trans_lt ((natDegree_radixPolynomial_lt base hb p hp).trans_le hC)
    have hD : (pderiv i p).totalDegree < base :=
      (totalDegree_pderiv_le_pred p i le_rfl).trans_lt ((Nat.sub_le _ _).trans_lt hp)
    have hNonzero : (radixWordPolynomial (q := q) base (pderiv i p)).natDegree < j.val :=
      (Polynomial.natDegree_map_le.trans_lt (natDegree_radixPolynomial_lt base hb _ hD)).trans_le
        (Nat.le_of_not_gt hj)
    have inactive : ¬ (j.val < base ^ vars ∧ j.val / base ^ i.val % base + 1 < base) :=
      fun h => hj h.1
    rw [radixDerivativeSchedule_eval _ _ _ _ hP, ite_eq_right inactive,
      Polynomial.coeff_eq_zero_of_natDegree_lt hNonzero]

private def gradientBlockRow {rows cols : ℕ} (b : Fin (rows * cols)) : Fin rows :=
  ⟨b.val / cols, (Nat.div_lt_iff_lt_mul (by
    by_contra! hc
    have he : cols = 0 := by omega
    have hb := b.isLt
    simp only [he, Nat.mul_zero, Nat.not_lt_zero] at hb)).mpr b.isLt⟩

private noncomputable def gradientArguments {q rows cols vars : ℕ} (base first : ℕ)
    (p : Fin rows → MvPolynomial (Fin vars) ℤ) (b : Fin (rows * cols)) :
    Fin (stationarityGradientWorker q cols (base ^ vars) base first b.val).literalCount → Bool :=
  polynomialPrefixBits (radixWordPolynomial base (p (gradientBlockRow b)))

private theorem stationarityGradientLoad_pack {source : LayerSchedule}
    {q rows cols vars base first : ℕ} (input : Fin source.literalCount → Bool)
    (p : Fin rows → MvPolynomial (Fin vars) ℤ)
    (hRead : ∀ (row : Fin rows) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos) :
    let worker := stationarityGradientWorker q cols (base ^ vars) base first
    let S := stationarityGradientFamily q rows cols (base ^ vars) base first
    (fun i : Fin S.literalCount =>
      (stationarityGradientLoad q cols (worker 0).width i.val).eval
        (source.contents input source.depth)) =
      parallelScheduleInputs (width := (worker 0).width)
        (gradientArguments (q := q) (cols := cols) base first p) := by
  intro worker S
  let W := worker 0
  let args := gradientArguments (q := q) (cols := cols) base first p
  have hw (b : Fin (rows * cols)) : (worker b.val).width = W.width := rfl
  have hd (b : Fin (rows * cols)) : (worker b.val).depth = W.depth := rfl
  funext wire
  obtain ⟨b, j, ha⟩ := exists_block_address (show Fin ((rows * cols) * W.width) from wire)
  have hwire : wire = ⟨b.val * W.width + j.val, block_address_lt b j⟩ := Fin.ext ha
  conv_rhs => rw [hwire, parallelScheduleInputs_at hw hd args]
  rw [stationarityGradientLoad, ha, block_address_div b j, block_address_mod b j]
  by_cases hj : j.val < stationarityGradientPrefix q
  · rw [ite_eq_left hj, AddressedGate.eval, LayerSchedule.contents, dite_eq_left hj]
    exact hRead (gradientBlockRow b) ⟨j.val, hj⟩
  · rw [ite_eq_right hj, AddressedGate.eval, LayerSchedule.contents, dite_eq_right hj]

/-- Every row has all of its spatial partials in contiguous, padded radix prefixes. -/
theorem stationarityGradientBank_contents {source : LayerSchedule}
    {q rows cols vars base first : ℕ} (hb : 1 < base) (hC : base ^ vars ≤ 2 ^ q)
    (hSpatial : first + cols ≤ vars) (input : Fin source.literalCount → Bool)
    (p : Fin rows → MvPolynomial (Fin vars) ℤ) (hp : ∀ row, (p row).totalDegree < base)
    (hRead : ∀ (row : Fin rows) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos)
    (row : Fin rows) (col : Fin cols) (position : Fin (stationarityGradientPrefix q)) :
    let S := stationarityGradientBank source q rows cols (base ^ vars) base first
    let i := stationaritySpatialCoordinate first hSpatial col
    S.contents input S.depth ((row.val * cols + col.val) * stationarityGradientPrefix q +
      position.val) =
      polynomialPrefixBits (radixWordPolynomial base (pderiv i (p row))) position := by
  intro S i
  let worker := stationarityGradientWorker q cols (base ^ vars) base first
  let W := worker 0
  let T := stationarityGradientFamily q rows cols (base ^ vars) base first
  let A := stationarityGradientLoad q cols W.width
  let F := source.routeInto T A
  let args := gradientArguments (q := q) (cols := cols) base first p
  let packed := parallelScheduleInputs (width := W.width) args
  let b : Fin (rows * cols) := ⟨row.val * cols + col.val, block_address_lt row col⟩
  let v := position.castLE W.resultCount_le
  let out := stationarityGradientStore q W.width
  let dst := bitSource ((rows * cols) * stationarityGradientPrefix q)
  let wire := b.val * stationarityGradientPrefix q + position.val
  have threshold : wire < dst.literalCount := block_address_lt b position
  have hw (j : Fin (rows * cols)) : (worker j.val).width = W.width := rfl
  have hd (j : Fin (rows * cols)) : (worker j.val).depth = W.depth := rfl
  have hframe : F.contents input F.depth = T.contents packed T.depth := by
    dsimp only [F, A, W, worker, packed, args]
    rw [LayerSchedule.routeInto_contents, stationarityGradientLoad_pack input p hRead]
  change (F.routeInto dst out).contents input (F.routeInto dst out).depth wire = _
  have hout := congrFun (F.routeInto_contents dst out input) wire
  rw [hout, bitSource_contents _ ⟨wire, threshold⟩]
  change (stationarityGradientStore q W.width (b.val * stationarityGradientPrefix q +
    position.val)).eval (F.contents input F.depth) = _
  rw [stationarityGradientStore, block_address_div b position, block_address_mod b position,
    AddressedGate.eval, hframe]
  change (parallelScheduleFamily worker (rows * cols) W.width W.depth).contents packed
    W.depth (b.val * W.width + v.val) = _
  rw [parallelScheduleFamily_contents hw hd args W.depth b v]
  change (worker b.val).contents (args b) (worker b.val).depth position.val = _
  have hrow : gradientBlockRow b = row := Fin.ext (block_address_div row col)
  have hcol : b.val % cols = col.val := block_address_mod row col
  have hcols : 1 ≤ cols := Nat.succ_le_of_lt ((Nat.zero_le col.val).trans_lt col.isLt)
  dsimp only [worker, stationarityGradientWorker, args, gradientArguments]
  rw [max_eq_left hcols, hcol, hrow]
  let D := radixDerivativeSchedule q (base ^ vars) base (base ^ i.val)
  change D.contents (polynomialPrefixBits (radixWordPolynomial base (p row))) D.depth
    position.val = _
  rw [← D.eval_eq_contents _ position]
  exact radixDerivativeSchedule_fullPrefix hb hC (p row) (hp row) i position

end RelativizedClasses
