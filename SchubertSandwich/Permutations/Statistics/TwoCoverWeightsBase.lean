import SchubertSandwich.FlagVarieties.TypeA.Permutations.ColumnPieri
import SchubertSandwich.Permutations.Statistics.ExchangeLength

/-! # Root weights on two upward transpositions

The cut indicator and the signed endpoint root give the coefficient of
`D_cut² - sum Xi²` along a two-step strong Bruhat path. Covers are characterized
by a finite gap-free ascent, using the one-based finitary exchange criterion.
-/

namespace Schubert.FinPermutation

open scoped BigOperators

/-- An ordered right transposition raises inversion length by exactly one. -/
def UpwardSwap {n : ℕ} (x : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : Prop :=
  e.1 < e.2 ∧ length (x * Equiv.swap e.1 e.2) = length x + 1

/-- Ordered endpoints and the finite inversion count decide an upward transposition. -/
instance upwardSwapDecidable {n : ℕ} (x : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    Decidable (UpwardSwap x e) := by
  unfold UpwardSwap
  infer_instance

/-- The signed coordinate of the root associated with an ordered transposition. -/
def rootEntry {n : ℕ} (i : Fin n) (e : Fin n × Fin n) : ℤ :=
  (if i = e.1 then 1 else 0) - (if i = e.2 then 1 else 0)

/-- A root crosses a cut when its left endpoint precedes the cut and its right follows. -/
def crossingEntry {n : ℕ} (cut : Fin (n - 1)) (e : Fin n × Fin n) : ℤ :=
  if e.1.val ≤ cut.val ∧ cut.val < e.2.val then 1 else 0

/-- The cut indicator equals one exactly for a crossing pair of positions. -/
@[simp] theorem crossingEntry_eq_one_iff {n : ℕ} (cut : Fin (n - 1))
    (e : Fin n × Fin n) :
    crossingEntry cut e = 1 ↔ e.1.val ≤ cut.val ∧ cut.val < e.2.val := by
  unfold crossingEntry
  split_ifs <;> simp_all

/-- The difference of the cut-product and the truncated signed-root inner product. -/
def twoCoverWeight {n : ℕ} (cut : Fin (n - 1)) (e f : Fin n × Fin n) : ℤ :=
  crossingEntry cut e * crossingEntry cut f -
    ∑ i : Fin n, if i.val ≤ cut.val then rootEntry i e * rootEntry i f else 0

private theorem positiveIndex_lt_iff {n : ℕ} (i j : Fin n) :
    (FinitaryPerm.positiveIndex n i).val < (FinitaryPerm.positiveIndex n j).val ↔ i < j := by
  change i.val + 1 < j.val + 1 ↔ i.val < j.val
  omega

private theorem gapFree_ofFinite_iff {n : ℕ} (x : Equiv.Perm (Fin n)) (p q : Fin n) :
    FinitaryPerm.GapFreeAscent (FinitaryPerm.ofFinite n x)
      (FinitaryPerm.positiveIndex n p).val (FinitaryPerm.positiveIndex n q).val ↔
    p < q ∧ x p < x q ∧
      ∀ j : Fin n, p < j → j < q → ¬(x p < x j ∧ x j < x q) := by
  constructor
  · intro h
    refine ⟨(positiveIndex_lt_iff p q).mp h.left_lt, ?_, ?_⟩
    · simpa only [FinitaryPerm.ofFinite_apply_position, positiveIndex_lt_iff] using h.value_lt
    · intro j hpj hjq hv
      apply h.gap (FinitaryPerm.positiveIndex n j).val
        ((positiveIndex_lt_iff p j).mpr hpj) ((positiveIndex_lt_iff j q).mpr hjq)
      simpa only [FinitaryPerm.ofFinite_apply_position, positiveIndex_lt_iff] using hv
  · rintro ⟨hpq, hv, hgap⟩
    refine ⟨(positiveIndex_lt_iff p q).mpr hpq, ?_, ?_⟩
    · simpa only [FinitaryPerm.ofFinite_apply_position, positiveIndex_lt_iff] using hv
    · intro k hpk hkq hbetween
      have hkbound : (k : ℕ) ≤ n := by
        have hqbound := (FinitaryPerm.positiveIndex n q).property
        change (k : ℕ) < q.val + 1 at hkq
        omega
      let j := (FinitaryPerm.positiveIndex n).symm ⟨k, hkbound⟩
      have hj : (FinitaryPerm.positiveIndex n j).val = k :=
        congrArg Subtype.val ((FinitaryPerm.positiveIndex n).apply_symm_apply ⟨k, hkbound⟩)
      rw [← hj] at hpk hkq hbetween
      apply hgap j ((positiveIndex_lt_iff p j).mp hpk) ((positiveIndex_lt_iff j q).mp hkq)
      simpa only [FinitaryPerm.ofFinite_apply_position, positiveIndex_lt_iff] using hbetween

/-- A finite upward cover is exactly an ascent with no intervening intermediate value. -/
theorem upwardSwap_iff_gap {n : ℕ} (x : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    UpwardSwap x e ↔ e.1 < e.2 ∧ x e.1 < x e.2 ∧
      ∀ j : Fin n, e.1 < j → j < e.2 → ¬(x e.1 < x j ∧ x j < x e.2) := by
  constructor
  · intro h
    have hpq := (positiveIndex_lt_iff e.1 e.2).mpr h.1
    have hlen : ((FinitaryPerm.ofFinite n x) *
        FinitaryPerm.swap (FinitaryPerm.positiveIndex n e.1).val
          (FinitaryPerm.positiveIndex n e.2).val).length =
        (FinitaryPerm.ofFinite n x).length + 1 := by
      rw [← FinitaryPerm.ofFinite_swap, ← FinitaryPerm.ofFinite_mul,
        FinitaryPerm.length_ofFinite, FinitaryPerm.length_ofFinite]
      exact h.2
    exact (gapFree_ofFinite_iff x e.1 e.2).mp
      ((FinitaryPerm.length_exchange_cover_iff hpq).mp hlen)
  · intro h
    refine ⟨h.1, ?_⟩
    have hlen := (FinitaryPerm.length_exchange_cover_iff
      ((positiveIndex_lt_iff e.1 e.2).mpr h.1)).mpr
      ((gapFree_ofFinite_iff x e.1 e.2).mpr h)
    rw [← FinitaryPerm.ofFinite_swap, ← FinitaryPerm.ofFinite_mul,
      FinitaryPerm.length_ofFinite, FinitaryPerm.length_ofFinite] at hlen
    exact hlen

/-- Each upward transposition exchanges an increasing pair of values. -/
theorem UpwardSwap.value_lt {n : ℕ} {x : Equiv.Perm (Fin n)} {e : Fin n × Fin n}
    (h : UpwardSwap x e) : x e.1 < x e.2 := (upwardSwap_iff_gap x e).mp h |>.2.1

/-- Crossing covers are upward transpositions with cut indicator one. -/
theorem monkStep_iff_upward_crossing {n : ℕ} (cut : Fin (n - 1))
    (x : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    MonkStep cut x e ↔ UpwardSwap x e ∧ crossingEntry cut e = 1 := by
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.2.2⟩, by simp only [crossingEntry, h.2.1, h.2.2.1, and_self, ite_true]⟩
  · rintro ⟨h, hc⟩
    have hcross : e.1.val ≤ cut.val ∧ cut.val < e.2.val := by
      by_contra hn
      simp only [crossingEntry, hn, ite_false] at hc
      norm_num at hc
    exact ⟨h.1, hcross.1, hcross.2, h.2⟩

/-- Two successive upward transpositions cannot use the same edge twice. -/
theorem UpwardSwap.ne_next {n : ℕ} {x : Equiv.Perm (Fin n)} {e f : Fin n × Fin n}
    (he : UpwardSwap x e) (hf : UpwardSwap (x * Equiv.swap e.1 e.2) f) : e ≠ f := by
  intro h
  subst f
  have hback : (x * Equiv.swap e.1 e.2) * Equiv.swap e.1 e.2 = x :=
    Equiv.mul_swap_mul_self e.1 e.2 x
  have hlen := hf.2
  rw [hback] at hlen
  have hfirst := he.2
  omega

/-- Increasing positions whose values are consecutive form an upward Bruhat cover. -/
theorem upwardSwap_of_gap_one {n : ℕ} (u : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (hgap : (u q).val = (u p).val + 1) : UpwardSwap u (p, q) := by
  apply (upwardSwap_iff_gap u (p, q)).mpr
  refine ⟨hpq, ?_, ?_⟩
  · change (u p).val < (u q).val
    omega
  · intro j _ _ hbetween
    have h1 : (u p).val < (u j).val := hbetween.1
    have h2 : (u j).val < (u q).val := hbetween.2
    omega

/-- A value gap of two is a cover when its unique intermediate value lies outside the interval. -/
theorem upwardSwap_of_gap_two {n : ℕ} (u : Equiv.Perm (Fin n)) (p q g : Fin n)
    (hpq : p < q) (hgap : (u q).val = (u p).val + 2)
    (hmid : (u g).val = (u p).val + 1) (hout : g ≤ p ∨ q ≤ g) :
    UpwardSwap u (p, q) := by
  apply (upwardSwap_iff_gap u (p, q)).mpr
  refine ⟨hpq, ?_, ?_⟩
  · change (u p).val < (u q).val
    omega
  · intro j hpj hjq hbetween
    have h1 : (u p).val < (u j).val := hbetween.1
    have h2 : (u j).val < (u q).val := hbetween.2
    have heq : u j = u g := Fin.ext (by omega)
    have hjg : j = g := u.injective heq
    subst j
    rcases hout with hgp | hqg
    · exact (not_lt_of_ge hgp) hpj
    · exact (not_lt_of_ge hqg) hjq

end Schubert.FinPermutation
