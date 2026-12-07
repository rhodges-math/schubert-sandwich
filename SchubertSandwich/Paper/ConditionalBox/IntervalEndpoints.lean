import SchubertSandwich.Paper.ConditionalBox.BoxComponentBounds

/-! # Component widths for intervals specified by their endpoints -/

noncomputable section

namespace Sandwich

open Set Schubert.FinPermutation

/-- Represent the nonpivot intervals by their centers and half lengths. -/
def TargetSlab.ofIntervals {d : ℕ} (j : Fin d) (a b lower upper : Fin d → ℝ) : TargetSlab d where
  pivot := j
  center i := (a i + b i) / 2
  halfWidth i := if i = j then 0 else (b i - a i) / 2
  lower := lower
  upper := upper

/-- The endpoint inequalities give valid bin and interval data. -/
theorem TargetSlab.ofIntervals_valid {d : ℕ} (j : Fin d) {a b lower upper : Fin d → ℝ}
    (hI : ∀ i ≠ j, a i ≤ b i) (hM : ∀ i, 0 ≤ lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1)
    (hPivot : 0 < lower j) : (TargetSlab.ofIntervals j a b lower upper).Valid := by
  refine ⟨fun i => ⟨?_, hM i⟩, hPivot⟩
  change 0 ≤ if i = j then 0 else (b i - a i) / 2
  split
  · rfl
  · rename_i hi
    linarith [hI i hi]

/-- The width expression uses the pivot bin minimum and the nonpivot interval lengths. -/
theorem TargetSlab.ofIntervals_width {d : ℕ} (j : Fin d) (a b lower upper : Fin d → ℝ)
    (C τ : ℝ) :
    (TargetSlab.ofIntervals j a b lower upper).widthBound C τ =
      C / lower j * (τ + (1 / 2 : ℝ) *
        ∑ i ∈ Finset.univ.erase j, upper i * (b i - a i)) := by
  unfold TargetSlab.widthBound
  simp only [TargetSlab.ofIntervals, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  ring

/-- The projection from interval endpoints is the union indexed by the admissible pairs. -/
theorem TargetSlab.ofIntervals_projection {n : ℕ} (c : TargetChart n) [DecidableEq c.Free]
    (f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ) (τ : ℝ) (j : Fin (2 * (n * n)))
    (a b lower upper : Fin (2 * (n * n)) → ℝ) :
    (TargetSlab.ofIntervals j a b lower upper).admissibleProjection c f τ =
      {y | ∃ x ∈ c.domain, ∃ η, c.AdmissibleNormal f x τ η ∧
        (∀ i, |η i| ∈ Icc (lower i) (upper i)) ∧
        (∀ i ≠ j, f x i ∈ Icc (a i) (b i)) ∧
        y ∈ Icc (f x j - τ) (f x j + τ)} := by
  have hI (i : Fin (2 * (n * n))) :
      Icc ((a i + b i) / 2 - (b i - a i) / 2)
        ((a i + b i) / 2 + (b i - a i) / 2) = Icc (a i) (b i) := by
    rw [show (a i + b i) / 2 - (b i - a i) / 2 = a i by ring,
      show (a i + b i) / 2 + (b i - a i) / 2 = b i by ring]
  have hPair (x : c.Free → ℝ) (η : Fin (2 * (n * n)) → ℝ) :
      (TargetSlab.ofIntervals j a b lower upper).admissiblePair c f τ x η ↔
        x ∈ c.domain ∧ c.AdmissibleNormal f x τ η ∧
          (∀ i, |η i| ∈ Icc (lower i) (upper i)) ∧ ∀ i ≠ j, f x i ∈ Icc (a i) (b i) := by
    unfold TargetSlab.admissiblePair
    simp only [TargetSlab.ofIntervals]
    apply and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => ?_)))
    exact forall_congr' fun i => forall_congr' fun hi => by rw [ite_eq_right hi, hI i]
  ext y
  constructor
  · intro hy
    obtain ⟨⟨⟨x, η⟩, h⟩, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hx, hn, hM, hI⟩ := (hPair x η).mp h
    exact ⟨x, hx, η, hn, hM, hI, hy⟩
  · rintro ⟨x, hx, η, hn, hM, hI, hy⟩
    exact mem_iUnion.mpr ⟨⟨(x, η), (hPair x η).mpr ⟨hx, hn, hM, hI⟩⟩, hy⟩

/-- Compact components of the interval union, with the width in terms of the
minimum pivot magnitude and the lengths of the nonpivot intervals. -/
def TargetIntervalComponents : Prop := by
  classical
  exact ∃ k : ℕ, 1 ≤ k ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (c : TargetChart n)
    (j : Fin (2 * (n * n))) (a b lower upper : Fin (2 * (n * n)) → ℝ),
    (∀ i ≠ j, a i ≤ b i) → (∀ i, 0 ≤ lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1) →
    0 < lower j → ∀ {τ : ℝ}, 0 < τ →
    let f := c.map u v w bal
    let J := {y | ∃ x ∈ c.domain, ∃ η, c.AdmissibleNormal f x τ η ∧
      (∀ i, |η i| ∈ Icc (lower i) (upper i)) ∧
      (∀ i ≠ j, f x i ∈ Icc (a i) (b i)) ∧ y ∈ Icc (f x j - τ) (f x j + τ)}
    Finite (ConnectedComponents J) ∧ ∀ y ∈ J, ∃ l r : ℝ, l ≤ r ∧
      connectedComponentIn J y = Icc l r ∧
      r - l ≤ (((2 ^ (n ^ k) : ℕ) : ℝ) / lower j) *
        (τ + (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase j, upper i * (b i - a i))

/-- Express the slab bound using the interval and bin endpoints. -/
theorem targetIntervalComponents_of_slabs (h : TargetAdmissibleBoxComponents) :
    TargetIntervalComponents := by
  classical
  obtain ⟨k, hk, hcomponents⟩ := h
  refine ⟨k, hk, ?_⟩
  intro n hn u v w bal c j a b lower upper hI hM hPivot τ hτ
  let box := TargetSlab.ofIntervals j a b lower upper
  have hv : box.Valid := TargetSlab.ofIntervals_valid j hI hM hPivot
  have hc := hcomponents hn u v w bal c box hv hτ
  have he := TargetSlab.ofIntervals_projection c (c.map u v w bal) τ j a b lower upper
  refine ⟨(congrArg (fun S : Set ℝ => Finite (ConnectedComponents S)) he).mp hc.1, ?_⟩
  simpa only [box, TargetSlab.ofIntervals_projection, TargetSlab.ofIntervals_width] using hc.2

end Sandwich
