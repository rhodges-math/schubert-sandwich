import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAppend
import SchubertSandwich.PolynomialSystems.Roadmaps.SignMoments

/-! # Restrict a chart to a subtree, with positive signs in the unused suffix -/

namespace PolynomialSystems

/-- Outside the tests the balanced tree uses a constant positive test. -/
def recoveryLocalSign {m k : ℕ} (first : ℕ) (s : Fin m → SignType) (i : Fin k) : SignType :=
  if h : first + i.val < m then s ⟨first + i.val, h⟩ else .pos

/-- Extend a subtree query by zero in all other chart coordinates. -/
def recoveryExtendPower {m k : ℕ} (first : ℕ) (e : Fin k → Fin 3) (i : Fin m) : Fin 3 :=
  if h : first ≤ i.val ∧ i.val - first < k then e ⟨i.val - first, h.2⟩ else 0

/-- Extending an exponent slice by zeros to the full coordinate space does not enlarge its
support. -/
theorem recoveryExtendPower_support_le {m k : ℕ} (first : ℕ) (e : Fin k → Fin 3) :
    (ternaryQuerySupport (recoveryExtendPower (m := m) first e)).card ≤ (ternaryQuerySupport
      e).card := by
  let A := ternaryQuerySupport (recoveryExtendPower (m := m) first e)
  let B := ternaryQuerySupport e
  have hx (x : A) : first ≤ x.val.val ∧ x.val.val - first < k := by
    have hn := (Finset.mem_filter.mp x.property).2
    by_contra h
    exact hn (dite_eq_right h)
  let embed (x : A) : B := ⟨⟨x.val.val - first, (hx x).2⟩, by
    have hn := (Finset.mem_filter.mp x.property).2
    rw [recoveryExtendPower, dite_eq_left (hx x)] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
  have hInj : Function.Injective embed := by
    intro x y h
    have he := congrArg (fun z : B => z.val.val) h
    change x.val.val - first = y.val.val - first at he
    apply Subtype.ext
    apply Fin.ext
    have hx' := (hx x).1
    have hy' := (hx y).1
    omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embed hInj

/-- The full character of the zero-extended exponent equals the character on the local sign
slice. -/
theorem recoveryExtendPower_character {m k : ℕ} (first : ℕ) (s : Fin m → SignType)
    (e : Fin k → Fin 3) :
    (∏ j, (signedInteger (s j)) ^ (recoveryExtendPower first e j).val) =
      ∏ i, (signedInteger (recoveryLocalSign first s i)) ^ (e i).val := by
  let f : Fin m → ℤ := fun j => (signedInteger (s j)) ^ (recoveryExtendPower first e j).val
  let g : Fin k → ℤ := fun i => (signedInteger (recoveryLocalSign first s i)) ^ (e i).val
  have hSpan {j : Fin m} (hj : f j ≠ 1) : first ≤ j.val ∧ j.val - first < k := by
    by_contra h
    exact hj (by simp [f, recoveryExtendPower, h])
  let index (j : Fin m) (hj : f j ≠ 1) : Fin k := ⟨j.val - first, (hSpan hj).2⟩
  have hTerm (j : Fin m) (hj : f j ≠ 1) : f j = g (index j hj) := by
    have he : first + (j.val - first) = j.val := Nat.add_sub_of_le (hSpan hj).1
    unfold f g
    rw [recoveryExtendPower, dite_eq_left (hSpan hj)]
    simp only [recoveryLocalSign, index, he, dite_eq_left j.isLt]
  change ∏ j ∈ Finset.univ, f j = ∏ i ∈ Finset.univ, g i
  apply Finset.prod_bij_ne_one (fun j _ hj => index j hj)
  · exact fun _ _ _ => Finset.mem_univ _
  · intro j _ hj l _ hl hh
    have he := congrArg Fin.val hh
    change j.val - first = l.val - first at he
    have hj' := (hSpan hj).1
    have hl' := (hSpan hl).1
    exact Fin.ext (by omega)
  · intro i _ hi
    have hm : first + i.val < m := by
      by_contra h
      exact hi (by simp [g, recoveryLocalSign, h, signedInteger])
    let j : Fin m := ⟨first + i.val, hm⟩
    have hLeft : first ≤ j.val ∧ j.val - first < k := by
      change first ≤ first + i.val ∧ first + i.val - first < k
      simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left, i.isLt]
    have he : f j = g i := by
      unfold f g
      rw [recoveryExtendPower, dite_eq_left hLeft]
      simp only [recoveryLocalSign, dite_eq_left hm, j, Nat.add_sub_cancel_left]
    have hj : f j ≠ 1 := fun h => hi (he.symm.trans h)
    exact ⟨j, Finset.mem_univ _, hj, Fin.ext (Nat.add_sub_cancel_left first _)⟩
  · exact fun j _ hj => hTerm j hj

/-- All candidate chart moments therefore ignore the fake tests and both outside slices. -/
theorem recoveryExtendPower_moment {X : Type*} {m k : ℕ} (points : Finset X)
    (first : ℕ) (signs : X → Fin m → SignType) (e : Fin k → Fin 3) :
    signMoment points signs (recoveryExtendPower first e) =
      signMoment points (fun x => recoveryLocalSign first (signs x)) e := by
  unfold signMoment
  apply Finset.sum_congr rfl
  intro x _
  exact recoveryExtendPower_character first (signs x) e

end PolynomialSystems
