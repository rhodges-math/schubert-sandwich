import SchubertSandwich.Paper.ConditionalBox.SlabIntervals
import SchubertSandwich.Paper.TargetPrefix.Intervals

/-! # A target coordinate in the signed-box projection -/

noncomputable section
namespace Sandwich

open CompactIncidence Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

/-- The chosen pivot and gap, with the nonpivot intervals and the target
coordinate in the projected union for the selected box or face. -/
def TargetAdmissiblePivotAndGap : Prop := by
  classical
  exact ∀ {n L b s : ℕ}, 2 ≤ n → 2 ≤ L → 0 < b → 1 ≤ s → s ≤ L →
    ∀ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
      (c : TargetChart n) (a : Fin L → Bool) (x : c.Free → ℝ), x ∈ c.domain →
    ∀ (η : Fin d[n] → ℝ) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)),
      let τ := encodedTargetRadius b d[n] L
      let t : Fin d[n] → ℝ := targetFromBits b a
      c.AdmissibleNormal (c.map u v w bal) x τ η → ‖c.map u v w bal x - t‖ ≤ τ →
      (∀ i, |η i| ∈ targetMagnitudeBin b (targetRadiusExponent d[n] L) (m i).val) →
      (∃ i, (m i).val = 0) →
      ∀ j ∈ (targetScoreOrder (fun i => (m i).val) s).head?,
        let box := targetPrefixSlab b s a m j
        let g := targetScoreGap (fun i => (m i).val) s
        (∀ i, targetScore (fun i => (m i).val) s j ≤ targetScore (fun i => (m i).val) s i) ∧
        (∀ i, targetScore (fun k => (m k).val) s i =
          targetScore (fun k => (m k).val) s j → j ≤ i) ∧
        (∃ i ≠ j, targetScore (fun k => (m k).val) s i =
          targetScore (fun k => (m k).val) s j + g) ∧
        (∀ i ≠ j, targetScore (fun k => (m k).val) s j + g ≤
          targetScore (fun k => (m k).val) s i) ∧
        targetScore (fun i => (m i).val) s j ≤ d[n] * L ∧
        (m j).val < targetRadiusExponent d[n] L ∧ box.Valid ∧
        (∀ i ≠ j, c.map u v w bal x i ∈
          Icc (box.center i - box.halfWidth i) (box.center i + box.halfWidth i)) ∧
        t j ∈ box.admissibleProjection c (c.map u v w bal) τ

/-- The interval witnesses are the selected chart point and the same
admissible normal used to choose the magnitude bins. -/
theorem targetAdmissiblePivotAndGap_spec : TargetAdmissiblePivotAndGap := by
  classical
  intro n L b s hn _ hb hs hsL u v w bal c a x hx η m
  dsimp only
  intro hη htarget hbins hzero j hj
  let d := d[n]
  let f := c.map u v w bal
  let τ := encodedTargetRadius b d L
  let t : Fin d → ℝ := targetFromBits b a
  let box := targetPrefixSlab b s a m j
  have hd : 2 ≤ d := by dsimp [d]; nlinarith
  obtain ⟨hfirst, hleast, hsecond, hgap, hmin, hmj⟩ :=
    targetPrefixScore_spec hd hsL m hzero j hj
  have hbox := targetPrefixSlab_valid b s a m j hmj
  have hI (i : Fin d) : f x i ∈
      Icc (box.center i - box.halfWidth i) (box.center i + box.halfWidth i) :=
    targetPrefixSlab_coord_mem hb hs hsL a m j i (f x) htarget
  refine ⟨hfirst, hleast, hsecond, hgap, hmin, hmj, hbox, fun i _ => hI i, ?_⟩
  have hPair : box.admissiblePair c f τ x η := ⟨hx, hη, hbins, fun i _ => hI i⟩
  have hτ : 0 < τ := pow_pos (targetRadix_pos _) _
  have hp : |t j - f x j| ≤ τ := by
    rw [abs_sub_comm]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg hτ.le).mp htarget j
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  refine mem_iUnion.mpr ⟨⟨(x, η), hPair⟩, ?_⟩
  change f x j - τ ≤ t j ∧ t j ≤ f x j + τ
  exact ⟨by linarith, by linarith⟩

/-- The normal bin of the pivot has positive lower endpoint, the off-pivot coordinates
lie in their prefix intervals, and the encoded pivot lies in its component of (6.15). -/
theorem targetPrefixComponent_spec {n L b s : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ L)
    (hb : 0 < b) (hs : 1 ≤ s) (hsL : s ≤ L)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (chart : TargetChart n) (a : Fin L → Bool) (x : chart.Free → ℝ) (hx : x ∈ chart.domain)
    (η : Fin d[n] → ℝ) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (hη : chart.AdmissibleNormal (chart.map u v w bal) x (encodedTargetRadius b d[n] L) η)
    (hNear : ‖chart.map u v w bal x - targetFromBits b a‖ ≤ encodedTargetRadius b d[n] L)
    (hBins : ∀ i, |η i| ∈ targetMagnitudeBin b (targetRadiusExponent d[n] L) (m i).val)
    (hZero : ∃ i, (m i).val = 0) (j : Fin d[n])
    (hj : j ∈ (targetScoreOrder (fun i => (m i).val) s).head?) :
    let box := targetPrefixSlab b s a m j
    let f := chart.map u v w bal
    let J := box.admissibleProjection chart f (encodedTargetRadius b d[n] L)
    (m j).val + targetCoordinateNumber j * s ≤ d[n] * L ∧
      (m j).val < targetRadiusExponent d[n] L ∧
      box.lower j = targetRadix b ^ ((m j).val + 1) ∧ 0 < box.lower j ∧
      (∀ i ≠ j, f x i ∈ Icc (box.center i - box.halfWidth i) (box.center i + box.halfWidth i)) ∧
      targetFromBits b a j ∈ connectedComponentIn J (targetFromBits b a j) := by
  obtain ⟨_, _, _, _, score, bin, valid, intervals, member⟩ := targetAdmissiblePivotAndGap_spec
    hn hL hb hs hsL u v w bal chart a x hx η m hη hNear hBins hZero j hj
  exact ⟨score, bin, ite_eq_left bin, valid.2, intervals, mem_connectedComponentIn member⟩

end Sandwich
