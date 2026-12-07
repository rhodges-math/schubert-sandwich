import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsBase

/-! # Two-box column endpoints with a fixed suffix

When the last positions are fixed, the first crossing cover is adjacent to the cut. A second
cover with a different left endpoint must cross from the preceding position
to the right endpoint of that adjacent pair.
-/

namespace Schubert.FinPermutation

private theorem fixed_suffix_lt {n : ℕ} (u : Equiv.Perm (Fin n)) (bound : ℕ)
    (hfix : ∀ i : Fin n, bound ≤ i.val → u i = i) (i : Fin n) (hi : i.val < bound) :
    (u i).val < bound := by
  by_contra hn
  have hf := hfix (u i) (Nat.le_of_not_gt hn)
  have he : u i = i := u.injective hf
  rw [he] at hn
  exact hn hi

private theorem monkStep_suffix_iff {n : ℕ} (cut : Fin (n - 1))
    (u : Equiv.Perm (Fin n)) (hfix : ∀ i : Fin n, cut.val - 1 ≤ i.val → u i = i)
    (edge : Fin n × Fin n) :
    MonkStep cut u edge ↔
      edge = ((adjacentPositionOfIndex cut).left, (adjacentPositionOfIndex cut).right) := by
  let b := (adjacentPositionOfIndex cut).left
  let c := (adjacentPositionOfIndex cut).right
  have hb : b.val = cut.val := rfl
  have hc : c.val = cut.val + 1 := rfl
  have hub : u b = b := hfix b (by rw [hb]; omega)
  have huc : u c = c := hfix c (by rw [hc]; omega)
  constructor
  · intro h
    have hg := (upwardSwap_iff_gap u edge).mp ⟨h.1, h.2.2.2⟩
    have hright : cut.val < edge.2.val := h.2.2.1
    have huq : u edge.2 = edge.2 := hfix edge.2 (by omega)
    have hpb : edge.1 = b := by
      by_contra hn
      have hne : edge.1.val ≠ b.val := fun h => hn (Fin.ext h)
      have hlt : edge.1.val < cut.val := by have := h.2.1; omega
      have hp_b : edge.1 < b := by change edge.1.val < b.val; omega
      have hb_q : b < edge.2 := by change b.val < edge.2.val; omega
      have hvalue : u edge.1 < b := by
        by_cases ha : edge.1.val < cut.val - 1
        · have hv := fixed_suffix_lt u (cut.val - 1) hfix edge.1 ha
          change (u edge.1).val < b.val
          omega
        · rw [hfix edge.1 (Nat.le_of_not_gt ha)]
          exact hp_b
      apply hg.2.2 b hp_b hb_q
      rw [hub, huq]
      exact ⟨hvalue, hb_q⟩
    have hqc : edge.2 = c := by
      by_contra hn
      have hne : edge.2.val ≠ c.val := fun h => hn (Fin.ext h)
      have hb_c : edge.1 < c := by rw [hpb]; exact (adjacentPositionOfIndex cut).left_lt_right
      have hc_q : c < edge.2 := by change c.val < edge.2.val; omega
      apply hg.2.2 c hb_c hc_q
      rw [hpb, hub, huc, huq]
      exact ⟨(adjacentPositionOfIndex cut).left_lt_right, hc_q⟩
    exact Prod.ext hpb hqc
  · rintro rfl
    have hu : UpwardSwap u (b, c) := by
      apply (upwardSwap_iff_gap u (b, c)).mpr
      refine ⟨(adjacentPositionOfIndex cut).left_lt_right, ?_, ?_⟩
      · change u b < u c
        rw [hub, huc]
        exact (adjacentPositionOfIndex cut).left_lt_right
      · intro j hbj hjc
        have h1 : b.val < j.val := hbj
        have h2 : j.val < c.val := hjc
        omega
    exact ⟨hu.1, le_rfl, Nat.lt_succ_self _, hu.2⟩

private theorem column_second_edge {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val)
    (u : Equiv.Perm (Fin n)) (hfix : ∀ i : Fin n, cut.val - 1 ≤ i.val → u i = i)
    (edge : Fin n × Fin n)
    (hstep : MonkStep cut (u * adjacentTransposition (adjacentPositionOfIndex cut)) edge)
    (hdifferent : (adjacentPositionOfIndex cut).left ≠ edge.1) :
    edge = ((adjacentPositionOfIndex
      (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).left,
      (adjacentPositionOfIndex cut).right) := by
  let a : Fin n := ⟨cut.val - 1, by have := cut.isLt; omega⟩
  let b := (adjacentPositionOfIndex cut).left
  let c := (adjacentPositionOfIndex cut).right
  have ha : a.val = cut.val - 1 := rfl
  have hb : b.val = cut.val := rfl
  have hc : c.val = cut.val + 1 := rfl
  have hua : u a = a := hfix a (by rw [ha])
  have hub : u b = b := hfix b (by rw [hb]; omega)
  have huc : u c = c := hfix c (by rw [hc]; omega)
  have hleft : edge.1.val < cut.val := by
    have hle := hstep.2.1
    have hne : edge.1.val ≠ cut.val := fun h => hdifferent (Fin.ext h.symm)
    omega
  have hright : cut.val < edge.2.val := hstep.2.2.1
  have huq : u edge.2 = edge.2 := hfix edge.2 (by omega)
  have hp_ne_b : edge.1 ≠ b := fun h => by have := congrArg Fin.val h; omega
  have hp_ne_c : edge.1 ≠ c := fun h => by have := congrArg Fin.val h; omega
  have ha_ne_b : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  have ha_ne_c : a ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hgap := (upwardSwap_iff_gap
    (u * adjacentTransposition (adjacentPositionOfIndex cut)) edge).mp
      ⟨hstep.1, hstep.2.2.2⟩
  have hpa : edge.1 = a := by
    by_contra hnot
    have hpval : edge.1.val ≠ a.val := fun h => hnot (Fin.ext h)
    have hp_a : edge.1 < a := by change edge.1.val < a.val; omega
    have ha_q : a < edge.2 := by change a.val < edge.2.val; omega
    apply hgap.2.2 a hp_a ha_q
    change u (Equiv.swap b c edge.1) < u (Equiv.swap b c a) ∧
      u (Equiv.swap b c a) < u (Equiv.swap b c edge.2)
    rw [Equiv.swap_apply_of_ne_of_ne hp_ne_b hp_ne_c,
      Equiv.swap_apply_of_ne_of_ne ha_ne_b ha_ne_c, hua]
    refine ⟨fixed_suffix_lt u (cut.val - 1) hfix edge.1 hp_a, ?_⟩
    by_cases hqc : edge.2 = c
    · rw [hqc, Equiv.swap_apply_right, hub]
      change a.val < b.val
      omega
    · have hqb : edge.2 ≠ b := fun h => by have := congrArg Fin.val h; omega
      rw [Equiv.swap_apply_of_ne_of_ne hqb hqc, huq]
      exact ha_q
  have hqc : edge.2 = c := by
    by_contra hnot
    have hqval : edge.2.val ≠ c.val := fun h => hnot (Fin.ext h)
    have hp_b : edge.1 < b := by change edge.1.val < b.val; omega
    have hb_q : b < edge.2 := by change b.val < edge.2.val; omega
    have hqb : edge.2 ≠ b := fun h => by have := congrArg Fin.val h; omega
    apply hgap.2.2 b hp_b hb_q
    change u (Equiv.swap b c edge.1) < u (Equiv.swap b c b) ∧
      u (Equiv.swap b c b) < u (Equiv.swap b c edge.2)
    rw [Equiv.swap_apply_of_ne_of_ne hp_ne_b hp_ne_c, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hqb hnot, hpa, hua, huc, huq]
    constructor
    · change a.val < c.val
      omega
    · change c.val < edge.2.val
      omega
  exact Prod.ext hpa hqc

private theorem column_second_step {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val)
    (u : Equiv.Perm (Fin n)) (hfix : ∀ i : Fin n, cut.val - 1 ≤ i.val → u i = i) :
    MonkStep cut (u * adjacentTransposition (adjacentPositionOfIndex cut))
      ((adjacentPositionOfIndex
        (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).left,
        (adjacentPositionOfIndex cut).right) := by
  let a : Fin n := ⟨cut.val - 1, by have := cut.isLt; omega⟩
  let b := (adjacentPositionOfIndex cut).left
  let c := (adjacentPositionOfIndex cut).right
  have hb : b.val = cut.val := rfl
  have hc : c.val = cut.val + 1 := rfl
  have hab : a < b := by change cut.val - 1 < cut.val; omega
  have hac : a < c := by change cut.val - 1 < cut.val + 1; omega
  have hua : u a = a := hfix a le_rfl
  have hub : u b = b := hfix b (by rw [hb]; omega)
  have huc : u c = c := hfix c (by rw [hc]; omega)
  have hu : UpwardSwap (u * adjacentTransposition (adjacentPositionOfIndex cut)) (a, c) := by
    apply (upwardSwap_iff_gap _ _).mpr
    refine ⟨hac, ?_, ?_⟩
    · change u (Equiv.swap b c a) < u (Equiv.swap b c c)
      rw [Equiv.swap_apply_of_ne_of_ne hab.ne hac.ne, Equiv.swap_apply_right, hua, hub]
      exact hab
    · intro j hjleft hjright
      have hj : j = b := by
        apply Fin.ext
        have hl : a.val < j.val := hjleft
        have hr : j.val < c.val := hjright
        dsimp only [a] at hl
        omega
      subst j
      change ¬ (u (Equiv.swap b c a) < u (Equiv.swap b c b) ∧
        u (Equiv.swap b c b) < u (Equiv.swap b c c))
      rw [Equiv.swap_apply_of_ne_of_ne hab.ne hac.ne,
        Equiv.swap_apply_left, Equiv.swap_apply_right, hua, hub, huc]
      intro h
      have hcb : c.val < b.val := h.2
      omega
  exact ⟨hu.1, by change a.val ≤ cut.val; dsimp [a]; omega,
    by change cut.val < c.val; omega, hu.2⟩

private theorem column_swap_product {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val) :
    adjacentTransposition (adjacentPositionOfIndex cut) *
        Equiv.swap (adjacentPositionOfIndex
          (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).left
          (adjacentPositionOfIndex cut).right = columnPieriFactor cut := by
  let a : Fin n := ⟨cut.val - 1, by have := cut.isLt; omega⟩
  let b := (adjacentPositionOfIndex cut).left
  let c := (adjacentPositionOfIndex cut).right
  have hab : a ≠ b := fun h => by
    have hv : cut.val - 1 = cut.val := congrArg Fin.val h
    omega
  have hac : a ≠ c := fun h => by
    have hv : cut.val - 1 = cut.val + 1 := congrArg Fin.val h
    omega
  have hbc : b ≠ c := (adjacentPositionOfIndex cut).left_ne_right
  have hpred : (adjacentPositionOfIndex
      (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).right = b := by
    apply Fin.ext
    change cut.val - 1 + 1 = cut.val
    omega
  rw [columnPieriFactor]
  simp only [adjacentTransposition]
  rw [hpred]
  change Equiv.swap b c * Equiv.swap a c = Equiv.swap a b * Equiv.swap b c
  apply Equiv.ext
  intro i
  change Equiv.swap b c (Equiv.swap a c i) = Equiv.swap a b (Equiv.swap b c i)
  by_cases hi_a : i = a
  · subst i
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  by_cases hi_b : i = b
  · subst i
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hbc, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
  by_cases hi_c : i = c
  · subst i
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
      Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hi_a hi_c, Equiv.swap_apply_of_ne_of_ne hi_b hi_c,
    Equiv.swap_apply_of_ne_of_ne hi_a hi_b]

/-- If the preceding and all later positions are fixed, the column endpoint is unique. -/
theorem columnPieriStep_fixed_suffix_iff {n : ℕ} (cut : Fin (n - 1))
    (hcut : 0 < cut.val) (u y : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, cut.val - 1 ≤ i.val → u i = i) :
    ColumnPieriStep cut u y ↔ y = u * columnPieriFactor cut := by
  constructor
  · rintro ⟨first, second, hfirst, hsecond, hdifferent, hy⟩
    have hf := (monkStep_suffix_iff cut u hfix first).mp hfirst
    subst first
    have hs := column_second_edge cut hcut u hfix second hsecond hdifferent
    subst second
    exact hy.trans (by
      simpa only [mul_assoc, adjacentTransposition] using
        congrArg (fun T : Equiv.Perm (Fin n) => u * T) (column_swap_product cut hcut))
  · rintro rfl
    let first := ((adjacentPositionOfIndex cut).left, (adjacentPositionOfIndex cut).right)
    let second := ((adjacentPositionOfIndex
      (⟨cut.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) cut.isLt⟩ : Fin (n - 1))).left,
      (adjacentPositionOfIndex cut).right)
    refine ⟨first, second, (monkStep_suffix_iff cut u hfix first).mpr rfl, ?_, ?_, ?_⟩
    · exact column_second_step cut hcut u hfix
    · intro he
      have hv := congrArg Fin.val he
      change cut.val = cut.val - 1 at hv
      omega
    · change u * columnPieriFactor cut =
        (u * adjacentTransposition (adjacentPositionOfIndex cut)) *
          Equiv.swap second.1 second.2
      rw [mul_assoc, column_swap_product cut hcut]

/-- From the identity, a positive-cut column step has precisely the column-factor endpoint. -/
theorem columnPieriStep_one_iff {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val)
    (y : Equiv.Perm (Fin n)) :
    ColumnPieriStep cut 1 y ↔ y = columnPieriFactor cut := by
  simpa only [one_mul] using
    columnPieriStep_fixed_suffix_iff cut hcut 1 y (fun _ _ => rfl)

end Schubert.FinPermutation
