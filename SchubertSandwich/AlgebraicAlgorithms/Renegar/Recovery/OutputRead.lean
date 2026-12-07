import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Output

/-! # Exact count and row readout of the clipped chart output -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Polynomial

/-- With an initial segment of active rows and fitting capacity, the count frame returns the exact
number of active rows. -/
theorem recoveryChartCountFrame_exact {S : LayerSchedule} {q capacity stride start count : ℕ}
    (input : Fin S.literalCount → Bool) (hc : count ≤ capacity) (hr : capacity ≤ 2 ^ q)
    (hActive : ∀ r : Fin capacity, S.contents input S.depth (start + r.val * stride) = decide
      (r.val < count))
    (bit : Fin (2 ^ q)) :
    let T := recoveryChartCountFrame S q capacity stride start
    T.contents input T.depth bit.val = modularBit (count : ZMod (2 ^ (2 ^ q))) bit := by
  intro T
  let W := wordSumSchedule q
  let args : Fin W.literalCount → Bool := fun j =>
    (recoveryChartCountRoute q capacity stride start j.val).eval (S.contents input S.depth)
  let values : ℕ → ZMod (2 ^ (2 ^ q)) := fun r => if r < count then 1 else 0
  have hInputs : args = wordSumInputs values := by
    funext wire
    obtain ⟨j, b, hw⟩ := exists_block_address wire
    have he : wire = ⟨j.val * (carryAdderSchedule q).width + b.val, block_address_lt j b⟩
      := Fin.ext hw
    change (recoveryChartCountRoute q capacity stride start wire.val).eval _ = wordSumInputs
      values wire
    rw [he, wordSumInputs_bit]
    simp only [recoveryChartCountRoute, block_address_div j b, block_address_mod j b]
    by_cases hb : b.val < 2 ^ q
    · rw [dite_eq_left hb]
      by_cases h : j.val < count
      · have hj : j.val < capacity := h.trans_le hc
        rw [show values j.val = 1 from ite_eq_left h, modularBit_one]
        by_cases hb0 : b.val = 0
        · rw [ite_eq_left ⟨hj, hb0⟩, AddressedGate.eval, hActive ⟨j.val, hj⟩]
          simp [h, hb0]
        · simp [hb0, AddressedGate.eval]
      · rw [show values j.val = 0 from ite_eq_right h]
        by_cases hj : j.val < capacity ∧ b.val = 0
        · rw [ite_eq_left hj, AddressedGate.eval, hActive ⟨j.val, hj.1⟩]
          simp [h, modularBit]
        · simp [hj, modularBit, AddressedGate.eval]
    · have hFalse : ¬ (j.val < capacity ∧ b.val = 0) := fun h => hb (h.2 ▸ Nat.two_pow_pos q)
      rw [dite_eq_right hb, ite_eq_right hFalse]
      rfl
  have hSum : (∑ r ∈ Finset.range (2 ^ q), values r) = (count : ZMod (2 ^ (2 ^ q))) := by
    change (∑ r ∈ Finset.range (2 ^ q), if r < count then 1 else 0) = _
    rw [← Finset.sum_filter, show (Finset.range (2 ^ q)).filter (fun r => r < count) =
      Finset.range count by ext j; simp; omega]
    simp
  have hFrame := LayerSchedule.routeCarryAlong_contents S W S.width
    (recoveryChartCountRoute q capacity stride start) AddressedGate.copy input
  calc
    _ = W.contents args W.depth bit.val :=
      (congrFun hFrame bit.val).trans (W.carryAlong_core _ _ (bit.isLt.trans_le W.resultCount_le))
    _ = _ := by
      rw [hInputs, ← W.eval_eq_contents (wordSumInputs values) bit, wordSumSchedule_eval, hSum]

/-- When row activity forms an initial segment, the chart output count word encodes its length. -/
theorem recoveryChartOutput_count {S : LayerSchedule} {q capacity tests stride start count : ℕ}
    (input : Fin S.literalCount → Bool) (hc : count ≤ capacity) (hr : capacity ≤ 2 ^ q)
    (hActive : ∀ r : Fin capacity, S.contents input S.depth (start + r.val * stride) = decide
      (r.val < count))
    (bit : Fin (2 ^ q)) :
    let T := recoveryChartOutput S q capacity tests stride start
    T.contents input T.depth bit.val = modularBit (count : ZMod (2 ^ (2 ^ q))) bit := by
  intro T
  rw [LayerSchedule.routeInto_contents]
  let j : Fin (2 ^ q + capacity * (1 + 2 * tests) + S.width) := ⟨bit.val, by
    have := bit.isLt; omega⟩
  rw [bitSource_contents (i := j)]
  change (recoveryChartOutputRoute q capacity tests stride start bit.val).eval _ = _
  rw [recoveryChartOutputRoute, ite_eq_left bit.isLt, AddressedGate.eval]
  exact recoveryChartCountFrame_exact input hc hr hActive bit

/-- A packed output row reads the corresponding bit of the original strided row. -/
theorem recoveryChartOutput_row {S : LayerSchedule} {q capacity tests stride start : ℕ}
    (input : Fin S.literalCount → Bool) (r : Fin capacity) (b : Fin (1 + 2 * tests))
    (hSrc : start + r.val * stride + b.val < S.width) :
    let T := recoveryChartOutput S q capacity tests stride start
    T.contents input T.depth (2 ^ q + (r.val * (1 + 2 * tests) + b.val)) =
      S.contents input S.depth (start + r.val * stride + b.val) := by
  intro T
  rw [LayerSchedule.routeInto_contents]
  let w := 1 + 2 * tests
  let j : Fin (2 ^ q + capacity * w + S.width) := ⟨2 ^ q + (r.val * w + b.val), by
      have h : r.val * w + b.val < capacity * w := block_address_lt r b
      omega⟩
  rw [bitSource_contents (i := j)]
  change (recoveryChartOutputRoute q capacity tests stride start (2 ^ q + (r.val * w +
    b.val))).eval _ = _
  unfold recoveryChartOutputRoute
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left (block_address_lt r b),
    block_address_div r b, block_address_mod r b, AddressedGate.eval]
  exact (congrFun (LayerSchedule.routeCarryAlong_contents S (wordSumSchedule q) S.width
    (recoveryChartCountRoute q capacity stride start) AddressedGate.copy input) _).trans
    ((wordSumSchedule q).carryAlong_retained _ _ le_rfl ⟨_, hSrc⟩)

/-- Given the packed table at the final merge boundary, the clipped rows and root count are
exact. -/
theorem recoveryChartOutput_spec {m n d : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {s : SamplingShape m n d}
    (table : CompressedSignTable (fun x : (sampleParameterPolynomial g s).roots.toFinset =>
      fun j => samplingRecoveredRootSigns g s x.val ((samplingSparseTestOrdinal m n
        d).index.symm j)))
    {S : LayerSchedule} (input : Fin S.literalCount → Bool) {q capacity stride start : ℕ}
    (hTable : table.size ≤ capacity) (hCapacity : capacity ≤ 2 ^ q)
    (hWidth : start + capacity * stride ≤ S.width) (hStride : 1 + 2 * (samplingSparseTestOrdinal m n
      d).size ≤ stride)
    (hRead : ∀ (r : Fin capacity) (b : Fin (1 + 2 * (samplingSparseTestOrdinal m n d).size)),
      S.contents input S.depth (start + r.val * stride + b.val) =
        if h : r.val < table.size then qeRetainedRowBits (table.pattern ⟨r.val, h⟩) b else false) :
    let T := recoveryChartOutput S q capacity (samplingSparseTestOrdinal m n d).size stride start
    (∀ bit : Fin (2 ^ q), T.contents input T.depth bit.val =
      modularBit ((sampleParameterPolynomial g s).roots.toFinset.card : ZMod (2 ^ (2 ^ q))) bit) ∧
    SamplingRecoveredRows g s capacity (fun i => T.contents input T.depth (2 ^ q + i)) := by
  intro T
  constructor
  · intro bit
    rw [← samplingCompressedChartSize_eq table]
    have hActive (r : Fin capacity) : S.contents input S.depth (start + r.val * stride) =
        decide (r.val < table.size) := by
      have h := hRead r 0
      simp only [Fin.val_zero, Nat.add_zero] at h
      by_cases hr : r.val < table.size <;> simpa [hr, qeRetainedRowBits] using h
    exact recoveryChartOutput_count input hTable hCapacity hActive bit
  · apply SamplingRecoveredRows.of_compressed table hTable
    intro r b
    have hBound : start + r.val * stride + b.val < S.width := by
      simpa only [Nat.add_assoc, Fin.val_castLE] using
        (Nat.add_lt_add_left (block_address_lt r (b.castLE hStride)) start).trans_le hWidth
    exact (recoveryChartOutput_row input r b hBound).trans (hRead r b)

end RelativizedClasses
