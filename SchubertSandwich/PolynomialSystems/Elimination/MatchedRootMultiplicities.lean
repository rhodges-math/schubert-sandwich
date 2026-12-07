import SchubertSandwich.PolynomialSystems.Elimination.LocalRootMatching
import SchubertSandwich.PolynomialSystems.Elimination.RootDiskSeparation
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Multiplicity and common-root counts for matched roots -/

namespace PolynomialSystems

open Polynomial Filter Topology

private theorem rootDiskCount_eq_rootMultiplicity (p : Polynomial ℂ) (center root : ℂ) (r : ℝ)
    (h : dist root center < r)
    (hUnique : ∀ a ∈ p.roots, dist a center < r → a = root) :
    rootDiskCount p center r = p.rootMultiplicity root := by
  classical
  rw [rootDiskCount, ← Polynomial.count_roots, Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro a ha
  exact ⟨fun hA => (hUnique a ha hA).symm, fun e => e ▸ h⟩

/-- Local root matching in disjoint disks preserves the multiplicity of each root. -/
theorem eventually_match_roots_with_multiplicity {T : Type*}
    [TopologicalSpace T] [FirstCountableTopology T] {d : ℕ}
    (p : T → Polynomial ℂ) (hp : ∀ t, (p t).Monic) (hd : ∀ t, (p t).natDegree = d)
    (t : T) (hc : ∀ j ≤ d, ContinuousAt (fun s => (p s).coeff j) t)
    (hCard : ∀ᶠ s in 𝓝 t, (p s).roots.toFinset.card = (p t).roots.toFinset.card)
    {r : ℝ} (hr : 0 < r)
    (hSep : ∀ a ∈ (p t).roots.toFinset, ∀ b ∈ (p t).roots.toFinset, a ≠ b → 2 * r < dist a b) :
    ∀ᶠ s in 𝓝 t, ∃ e : (p t).roots.toFinset ≃ (p s).roots.toFinset,
      (∀ a, dist (e a).val a.val < r) ∧
      ∀ a, (p s).rootMultiplicity (e a).val = (p t).rootMultiplicity a.val := by
  let S := (p t).roots.toFinset
  have hMatch := eventually_match_distinct_roots p hp hd t hc hCard hr (fun a ha b hb hab =>
    hSep a (Multiset.mem_toFinset.mpr ha) b (Multiset.mem_toFinset.mpr hb) hab)
  have hRadius : r < 2 * r := by linarith
  have hCount (a : S) :
      ∀ᶠ s in 𝓝 t, rootDiskCount (p s) a.val r = rootDiskCount (p t) a.val r := by
    apply eventually_rootDiskCount_eq p hp hd t hc
    intro b hb
    by_cases h : b = a.val
    · rw [h, dist_self]
      exact hr.ne
    · exact (hRadius.trans (hSep b (Multiset.mem_toFinset.mpr hb) a.val a.property h)).ne'
  filter_upwards [hMatch, eventually_all.mpr hCount] with s hs hCounts
  obtain ⟨e, he⟩ := hs
  refine ⟨e, he, fun a => ?_⟩
  have h₁ := rootDiskCount_eq_rootMultiplicity (p s) a.val (e a).val r (he a) (fun b hb hB => by
    let y : (p s).roots.toFinset := ⟨b, Multiset.mem_toFinset.mpr hb⟩
    exact congrArg Subtype.val (eq_matchedRoot_of_mem_disk hSep e he a y hB))
  have h₂ := rootDiskCount_eq_rootMultiplicity (p t) a.val a.val r (by rw [dist_self]; exact hr)
    (fun b hb hB => by
      by_contra hne
      exact (not_lt_of_gt (hRadius.trans (hSep b (Multiset.mem_toFinset.mpr hb) a.val a.property
        hne))) hB)
  rw [← h₁, hCounts, h₂]

/-- A nonzero derivative evaluation bounds the multiplicity at that point. -/
theorem rootMultiplicity_le_of_deriv_ne_zero {K : Type*} [Field K] {p : Polynomial K}
    {x : K} {k : ℕ} (h : ((derivative^[k]) p).eval x ≠ 0) :
    p.rootMultiplicity x ≤ k := by
  by_contra! hn
  exact h (isRoot_iterate_derivative_of_lt_rootMultiplicity hn)

/-- The derivative at exactly the root multiplicity is nonzero in characteristic zero. -/
theorem derivative_eval_multiplicity_ne_zero {K : Type*} [Field K] [CharZero K] {p : Polynomial K}
    (hp : p ≠ 0) (x : K) :
    ((derivative^[p.rootMultiplicity x]) p).eval x ≠ 0 := by
  intro hz
  have h := lt_rootMultiplicity_of_isRoot_iterate_derivative hp (n := p.rootMultiplicity x)
    (fun j hj => by
      rcases lt_or_eq_of_le hj with hlt | he
      · exact isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
      · rw [he]
        exact hz)
  exact (Nat.lt_irrefl _) h

/-- At a point, the multiplicity in a gcd is the smaller multiplicity of its
two nonzero inputs. -/
theorem rootMultiplicity_gcd_eq_min {K : Type*} [Field K] [DecidableEq K]
    {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0) (x : K) :
    (EuclideanDomain.gcd p q).rootMultiplicity x = min (p.rootMultiplicity x) (q.rootMultiplicity
      x) := by
  have hg : EuclideanDomain.gcd p q ≠ 0 :=
    fun he => hp (zero_dvd_iff.mp (he ▸ EuclideanDomain.gcd_dvd_left _ _))
  apply le_antisymm
  · exact le_min (rootMultiplicity_le_rootMultiplicity_of_dvd hp (EuclideanDomain.gcd_dvd_left _
    _) x)
      (rootMultiplicity_le_rootMultiplicity_of_dvd hq (EuclideanDomain.gcd_dvd_right _ _) x)
  · refine (le_rootMultiplicity_iff hg).mpr (EuclideanDomain.dvd_gcd ?_ ?_)
    · exact (pow_dvd_pow _ (min_le_left _ _)).trans (pow_rootMultiplicity_dvd _ _)
    · exact (pow_dvd_pow _ (min_le_right _ _)).trans (pow_rootMultiplicity_dvd _ _)

/-- Summing a divisor's multiplicities over every root of the dividend gives its degree. -/
theorem sum_rootMultiplicity_of_dvd {p q : Polynomial ℂ} (hp : p ≠ 0) (h : q ∣ p) :
    (∑ a ∈ p.roots.toFinset, q.rootMultiplicity a) = q.natDegree := by
  classical
  simp_rw [← Polynomial.count_roots q]
  rw [Multiset.sum_count_eq_card (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_of_le
    (Polynomial.roots.le_of_dvd hp h) ha)), IsAlgClosed.card_roots_eq_natDegree]

end PolynomialSystems
