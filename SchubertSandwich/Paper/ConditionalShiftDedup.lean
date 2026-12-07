import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Defs

/-! # Select one certificate by its least shift -/

namespace Sandwich

variable {Certificate Root : Type*}

/-- A certificate occurs at the first shift that certifies its root. -/
def FirstCertifyingShift (root : Certificate → Root) (shift : Certificate → ℕ)
    (q : Certificate) : Prop :=
  ∀ q', root q' = root q → shift q ≤ shift q'

/-- If each root appears and a shift gives at most one certificate for it, the
first certificates count the roots exactly once. -/
noncomputable def firstCertifyingShiftEquiv (root : Certificate → Root)
    (shift : Certificate → ℕ) (cover : Function.Surjective root)
    (unique : ∀ q q', root q = root q' → shift q = shift q' → q = q') :
    {q // FirstCertifyingShift root shift q} ≃ Root := by
  classical
  let f : {q // FirstCertifyingShift root shift q} → Root := fun q => root q.val
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    apply Subtype.ext
    exact unique _ _ hab (le_antisymm (a.property _ hab.symm) (b.property _ hab))
  · intro x
    obtain ⟨q, hq⟩ := cover x
    have h : ∃ k : ℕ, ∃ a, root a = x ∧ shift a = k := ⟨shift q, q, hq, rfl⟩
    obtain ⟨a, ha, hs⟩ := Nat.find_spec h
    refine ⟨⟨a, ?_⟩, ha⟩
    intro b hb
    rw [hs]
    exact Nat.find_min' h ⟨b, hb.trans ha, rfl⟩

end Sandwich
