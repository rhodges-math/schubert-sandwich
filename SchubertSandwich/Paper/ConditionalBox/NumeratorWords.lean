import SchubertSandwich.Paper.ConditionalBox.NumeratorRotations
import Mathlib.Data.Finset.Union

/-! # Ordered products of the rotations on disjoint source indices -/

noncomputable section

namespace Sandwich

open CompactIncidence

/-- An ordered product of independent numerator matrices uses the union of their factors. -/
def BoxMatrixNumerator.orderedProduct {d n m : ℕ} (s : Fin m → Finset (Fin d))
    (M : Fin m → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (num : ∀ i, BoxMatrixNumerator (s i) (M i))
    (independent : Pairwise (fun i j => Disjoint (s i) (s j))) :
    BoxMatrixNumerator (Finset.univ.biUnion s) (fun x => (List.ofFn (fun i => M i x)).prod) := by
  induction m with
  | zero =>
    have e : Finset.univ.biUnion s = ∅ := by
      ext a
      simp
    rw [e]
    simpa only [List.ofFn_zero, List.prod_nil] using (BoxMatrixNumerator.one (d := d) (n := n))
  | succ m ih =>
    let tail := Finset.univ.biUnion (s ∘ Fin.succ)
    have hu : Finset.univ.biUnion s = s 0 ∪ tail := by
      ext a
      simp only [tail, Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply,
        Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.cases (motive := fun j => a ∈ s j → _) Or.inl
          (fun j hj => Or.inr ⟨j, hj⟩) i hi
      · rintro (ha | ⟨i, hi⟩)
        · exact ⟨0, ha⟩
        · exact ⟨i.succ, hi⟩
    have hd : Disjoint (s 0) tail := by
      apply Finset.disjoint_left.mpr
      intro a h₀ htail
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp htail
      have hne : (0 : Fin (m + 1)) ≠ i.succ := by
        intro h
        have hv := congrArg Fin.val h
        change 0 = i.val + 1 at hv
        omega
      exact Finset.disjoint_left.mp (independent hne) h₀ hi
    have tailNum := ih (s := s ∘ Fin.succ) (M := M ∘ Fin.succ) (fun i => num i.succ)
      (fun i j h => independent (fun eq => h (Fin.succ_injective _ eq)))
    rw [hu]
    simpa only [List.ofFn_succ, List.prod_cons, Function.comp_apply] using (num 0).mul tailNum hd

private theorem rotationIndexPairs_disjoint {m d : ℕ} (e : Fin m ⊕ Fin m ↪ Fin d) :
    Pairwise (fun i j : Fin m =>
      Disjoint ({e (.inl i), e (.inr i)} : Finset (Fin d)) {e (.inl j), e (.inr j)}) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;>
    simp only [e.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, hij, or_self] at hj

private theorem rotationIndexPairs_union {m d : ℕ} (e : Fin m ⊕ Fin m ↪ Fin d) :
    (Finset.univ.biUnion (fun i : Fin m => {e (.inl i), e (.inr i)})) = Finset.univ.map e := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_map.mpr ⟨.inl i, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.mpr ⟨.inr i, Finset.mem_univ _, rfl⟩
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    cases i with
    | inl i => exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
    | inr i => exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩

/-- A polar word clears each of its radius and angle factors once. -/
def targetBoxWordNumerator {d n : ℕ} (negative : Fin d → Bool) (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ Fin d) :
    BoxMatrixNumerator (Finset.univ.map e) (fun x =>
      polarDiskWord word (fun i => x (e (.inl i)))
        (fun i => rationalSemicircleAngle (negative (e (.inr i))) (x (e (.inr i))))) := by
  let s (i : Fin word.length) : Finset (Fin d) := {e (.inl i), e (.inr i)}
  let M (i : Fin word.length) (x : Fin d → ℝ) :=
    diskRotation (word.get i) ((x (e (.inl i)) : ℂ) *
      unitPhase (rationalSemicircleAngle (negative (e (.inr i))) (x (e (.inr i)))))
  have h i : e (.inl i) ≠ e (.inr i) := fun eq => Sum.inl_ne_inr (e.injective eq)
  let num (i : Fin word.length) : BoxMatrixNumerator (s i) (M i) :=
    targetBoxDiskRotationNumerator (negative (e (.inr i))) (word.get i)
      (e (.inl i)) (e (.inr i)) (h i)
  rw [← rotationIndexPairs_union e]
  exact BoxMatrixNumerator.orderedProduct s M num (rotationIndexPairs_disjoint e)

end Sandwich
