import SchubertSandwich.Paper.ConditionalTargetIntervals

/-! # Decoding positions and advances in the truth table -/

noncomputable section

namespace Sandwich

/-- At small gaps read one advised bit. At large gaps clip the quotient to the table end. -/
def targetAdvanceLength (d L s g : ℕ) : ℕ :=
  if g < 4 * d then 1 else min (L - s + 1) (g / (2 * d))

/-- Every start still in the table advances by a positive clipped amount. -/
theorem targetAdvance_valid {d L s g : ℕ} (hd : 0 < d) :
    1 ≤ targetAdvanceLength d L s g ∧ targetAdvanceLength d L s g ≤ L - s + 1 := by
  unfold targetAdvanceLength
  split
  · omega
  rename_i hg
  have hdd : 0 < 2 * d := by omega
  have hq : 2 ≤ g / (2 * d) := (Nat.le_div_iff_mul_le hdd).mpr (by omega)
  exact ⟨le_min (Nat.succ_le_succ (Nat.zero_le _)) (by omega), min_le_left _ _⟩

/-- The remaining starts of the digit schedule for a given fuel and index. -/
def targetStartsFrom {d : ℕ} (L : ℕ) (m : Fin d → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, s => if L < s then [] else
      s :: targetStartsFrom L m fuel (s + targetAdvanceLength d L s (targetScoreGap m s))

/-- All starts of the deterministic schedule, beginning at one. -/
def targetStarts {d : ℕ} (L : ℕ) (m : Fin d → ℕ) : List ℕ :=
  targetStartsFrom L m L 1

private theorem regularStarts_range {d L : ℕ} (m : Fin d → ℕ) (fuel s : ℕ) :
    ∀ t ∈ targetStartsFrom L m fuel s, s ≤ t ∧ t ≤ L := by
  induction fuel generalizing s with
  | zero => simp [targetStartsFrom.eq_1]
  | succ fuel ih =>
    simp only [targetStartsFrom.eq_2]
    split
    · simp
    rename_i hs
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨le_rfl, le_of_not_gt hs⟩
    obtain ⟨hle, hhi⟩ := ih _ _ ht
    exact ⟨(Nat.le_add_right _ _).trans hle, hhi⟩

private theorem regularStarts_separated {d L : ℕ} (m : Fin d → ℕ) (fuel s : ℕ) :
    ∀ x ∈ targetStartsFrom L m fuel s, ∀ y ∈ targetStartsFrom L m fuel s, x < y →
      x + targetAdvanceLength d L x (targetScoreGap m x) ≤ y := by
  induction fuel generalizing s with
  | zero => simp [targetStartsFrom.eq_1]
  | succ fuel ih =>
    simp only [targetStartsFrom.eq_2]
    split
    · simp
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (lt_irrefl _ hxy).elim
      · exact (regularStarts_range m _ _ _ hy).1
    rcases List.mem_cons.mp hy with rfl | hy
    · have hb := (regularStarts_range m _ _ _ hx).1
      exact (Nat.not_le_of_gt hxy ((Nat.le_add_right _ _).trans hb)).elim
    · exact ih _ x hx y hy hxy

private theorem regularStarts_nodup {d L : ℕ} (m : Fin d → ℕ) (fuel s : ℕ)
    (hd : 0 < d) : (targetStartsFrom L m fuel s).Nodup := by
  induction fuel generalizing s with
  | zero => simp [targetStartsFrom.eq_1]
  | succ fuel ih =>
    simp only [targetStartsFrom.eq_2]
    split
    · exact List.nodup_nil
    refine List.nodup_cons.mpr ⟨?_, ih _⟩
    intro h
    have hp := (regularStarts_range m _ _ _ h).1
    have hq := (targetAdvance_valid (L := L) (s := s) (g := targetScoreGap m s) hd).1
    omega

/-- The schedule records valid starts in strictly increasing order, separated
by the prescribed amount at each earlier start. -/
theorem targetStarts_spec {d L : ℕ} (m : Fin d → ℕ) (hd : 0 < d) :
    (∀ s ∈ targetStarts L m, 1 ≤ s ∧ s ≤ L) ∧
    (targetStarts L m).Nodup ∧
    ∀ s ∈ targetStarts L m, ∀ t ∈ targetStarts L m, s < t →
      s + targetAdvanceLength d L s (targetScoreGap m s) ≤ t := by
  have he : targetStarts L m = targetStartsFrom L m L 1 := rfl
  rw [he]
  exact ⟨regularStarts_range m L 1, regularStarts_nodup m L 1 hd,
    regularStarts_separated m L 1⟩

private theorem regularStarts_covers {d L : ℕ} (m : Fin d → ℕ) (hd : 0 < d)
    (fuel s : ℕ) (hfuel : L < s + fuel) (r : ℕ) (hs : s ≤ r) (hr : r ≤ L) :
    ∃ t ∈ targetStartsFrom L m fuel s,
      t ≤ r ∧ r < t + targetAdvanceLength d L t (targetScoreGap m t) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have hsL : s ≤ L := hs.trans hr
    simp only [targetStartsFrom.eq_2, ite_eq_right (not_lt_of_ge hsL)]
    let next := s + targetAdvanceLength d L s (targetScoreGap m s)
    by_cases hloc : r < next
    · exact ⟨s, List.mem_cons_self, hs, hloc⟩
    have hq := (targetAdvance_valid (L := L) (s := s) (g := targetScoreGap m s) hd).1
    have hf : L < next + fuel := by unfold next; omega
    obtain ⟨t, hmem, ht, hnext⟩ := ih next hf (le_of_not_gt hloc)
    exact ⟨t, List.mem_cons_of_mem _ hmem, ht, hnext⟩

/-- Each digit belongs to exactly one block of the deterministic schedule. -/
theorem targetStart_unique {d L r : ℕ} (m : Fin d → ℕ) (hd : 0 < d)
    (hr₁ : 1 ≤ r) (hr : r ≤ L) :
    ∃! s, s ∈ targetStarts L m ∧ s ≤ r ∧
      r < s + targetAdvanceLength d L s (targetScoreGap m s) := by
  have he : targetStarts L m = targetStartsFrom L m L 1 := rfl
  obtain ⟨s, hmem, hle, hlt⟩ := regularStarts_covers m hd L 1 (by omega) r hr₁ hr
  refine ⟨s, ⟨he.symm ▸ hmem, hle, hlt⟩, ?_⟩
  intro t ht
  obtain ⟨ht, htr, htail⟩ := ht
  have hpair := (targetStarts_spec (L := L) m hd).2.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hsep := hpair t ht s (he.symm ▸ hmem) h
    omega
  · have hsep := hpair s (he.symm ▸ hmem) t ht h
    omega

/-- The small-gap and endpoint rules recover the bits in a scheduled block. -/
def TargetDecodingRule : Prop :=
  ∀ {d L b s g : ℕ}, 2 ≤ d → 2 ≤ L → 4 ≤ b → 1 ≤ s → s ≤ L →
    ∀ (m : ℕ) (j : Fin d) (a : Fin L → Bool),
      m + targetCoordinateNumber j * s ≤ d * L →
      let K := targetRadiusExponent d L
      let J := targetCoordinateNumber j
      let q := targetAdvanceLength d L s g
      (g < 4 * d → q = 1) ∧
      (4 * d ≤ g → q = min (L - s + 1) (g / (2 * d)) ∧ 0 < q ∧
        ∀ r : Fin L, s ≤ r.val + 1 → r.val + 1 < s + q →
          let R := r.val + 1
          2 * (J * R) ≤ 2 * (J * s) + g ∧ J * R ≤ d * L ∧
          3 * d * L + 8 * d ≤ K - m ∧
          targetGapWidth b K m J s g ≤ targetRadix b ^ (J * R + 2) ∧
          ∀ e e' : ℝ, e ≤ targetFromBits b a j →
            targetFromBits b a j - e ≤ targetGapWidth b K m J s g →
            |e' - e| ≤ targetRadix (b * d * L + 5) →
            let y := (2 : ℝ) ^ (b * J * R) * e'
            |y - (round y : ℝ)| < 1 / 2 ∧
              round y % 2 = (if a r then 1 else 0))

/-- The large-gap range permits one endpoint to be used through the last digit of the block. -/
theorem targetDecodingBlock_bounds {d L b s g m : ℕ} (hd : 2 ≤ d)
    (hg : 4 * d ≤ g) (j : Fin d) (r : Fin L) (hrs : s ≤ r.val + 1)
    (hrq : r.val + 1 < s + targetAdvanceLength d L s g) (hm : m ≤ d * L) :
    let J := targetCoordinateNumber j
    let R := r.val + 1
    let K := targetRadiusExponent d L
    2 * (J * R) ≤ 2 * (J * s) + g ∧ J * R ≤ d * L ∧ 3 * d * L + 8 * d ≤ K - m ∧
      targetGapWidth b K m J s g ≤ targetRadix b ^ (J * R + 2) := by
  dsimp only
  let J := targetCoordinateNumber j
  let R := r.val + 1
  have hJ : J ≤ d := Nat.succ_le_of_lt j.isLt
  have hR : R ≤ L := Nat.succ_le_of_lt r.isLt
  have hq : targetAdvanceLength d L s g ≤ g / (2 * d) := by
    simp [targetAdvanceLength, not_lt_of_ge hg]
  have hstep : R - s ≤ g / (2 * d) := by omega
  have hdiff : 2 * J * (R - s) ≤ g :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hJ) hstep).trans (Nat.mul_div_le g (2 * d))
  have hspeed : 2 * (J * R) ≤ 2 * (J * s) + g := by
    calc
      2 * (J * R) = 2 * (J * (s + (R - s))) :=
        congrArg (fun x => 2 * (J * x)) (Nat.add_sub_of_le hrs).symm
      _ = 2 * (J * s) + 2 * J * (R - s) := by ring
      _ ≤ _ := Nat.add_le_add_left hdiff _
  have hrank : J * R ≤ d * L := Nat.mul_le_mul hJ hR
  have hK : 3 * d * L + 8 * d ≤ targetRadiusExponent d L - m := by
    have h := show targetRadiusExponent d L = 4 * (d * L) + 8 * d by
      unfold targetRadiusExponent
      ring
    rw [h, mul_assoc]
    omega
  refine ⟨hspeed, hrank, hK, ?_⟩
  have hlo : J * R + 4 ≤ targetRadiusExponent d L - m := by
    rw [mul_assoc] at hK
    omega
  have hhi : J * R + 4 ≤ J * s + g := by omega
  have hboth := le_min hlo hhi
  have hint : ((J * R + 4 : ℕ) : ℤ) ≤
      (min (targetRadiusExponent d L - m) (J * s + g) : ℕ) := by exact_mod_cast hboth
  have hb : targetRadix b ≤ 1 := by
    simpa [targetRadix] using targetRadix_antitone b.zero_le
  unfold targetGapWidth
  rw [← zpow_natCast]
  apply zpow_le_zpow_right_of_le_one₀ (targetRadix_pos b) hb
  change ((J * R + 2 : ℕ) : ℤ) ≤
    ((min (targetRadiusExponent d L - m) (J * s + g) : ℕ) : ℤ) - 2
  push_cast at hint ⊢
  omega

/-- A uniform bound on the number of starts in the digit schedule. -/
def TargetNumberOfAdvances : Prop :=
  ∃ C : ℕ, ∀ {d L : ℕ}, 2 ≤ d → 2 ≤ L → ∀ m : Fin d → ℕ,
    (targetStarts L m).length ≤ C * d ^ 3 * Nat.clog 2 (L + 2)

end Sandwich
