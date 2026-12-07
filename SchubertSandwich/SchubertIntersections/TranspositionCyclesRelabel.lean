import SchubertSandwich.Permutations.Statistics.TranspositionCycles

/-! # Relabeling permutation cycles

An equivalence of finite label types induces an equivalence of their cycle quotients.
The orbit relation and the number of classes are therefore unchanged by relabeling.
-/

namespace SchubertIntersections

open Equiv Equiv.Perm

/-- Relabeling a permutation preserves the orbit relation at corresponding points. -/
theorem sameCycle_permCongr {α β : Type*} (e : α ≃ β) (f : Perm α) (x y : α) :
    SameCycle (e.permCongr f) (e x) (e y) ↔ SameCycle f x y := by
  have hpow (k : ℤ) : ((e.permCongr f) ^ k) (e x) = e ((f ^ k) x) := by
    change ((e.permCongrHom f) ^ k) (e x) = e ((f ^ k) x)
    rw [← map_zpow]
    change e ((f ^ k) (e.symm (e x))) = e ((f ^ k) x)
    rw [e.symm_apply_apply]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, e.injective ((hpow k).symm.trans hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (hpow k).trans (congrArg e hk)⟩

/-- Relabeling induces the corresponding bijection of complete cycle classes. -/
noncomputable def cycleClassRelabel {α β : Type*} (e : α ≃ β) (f : Perm α) :
    Quotient (SameCycle.setoid f) ≃ Quotient (SameCycle.setoid (e.permCongr f)) :=
  Quotient.congr e (fun a b => (sameCycle_permCongr e f a b).symm)

/-- The number of cycle classes is independent of the chosen equivalent label type. -/
@[simp] theorem permutationCycleCount_relabel {α β : Type*} (e : α ≃ β) (f : Perm α) :
    permutationCycleCount (e.permCongr f) = permutationCycleCount f :=
  (Nat.card_congr (cycleClassRelabel e f)).symm

end SchubertIntersections
