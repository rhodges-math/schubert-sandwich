import SchubertSandwich.SchubertIntersections.MonkPaths
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting crossing chains by their final step

The earlier transpositions determine the predecessor. A cover of that predecessor
at the last cut has a unique sorted transposition, so each earlier chain extends
in exactly one way when the final cover exists.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation (MonkCover MonkStep)
open scoped BigOperators Classical

private theorem monkPathVertex_snoc_prefix {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) (edge : Fin n × Fin n) (j : ℕ) (hj : j ≤ m) :
    monkPathVertex u (Fin.snoc edges edge) j = monkPathVertex u edges j := by
  unfold monkPathVertex
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [List.take_append_of_le_length (by simpa only [List.length_ofFn] using hj)]

/-- A chain extended by one final transposition consists of a chain to its predecessor
and one admissible step to its target. -/
theorem monkChain_snoc_iff {n m : ℕ} (cut : Fin (n - 1)) (cuts : Fin m → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) (edge : Fin n × Fin n)
    (edges : Fin m → Fin n × Fin n) :
    let z := monkPathVertex u edges m
    MonkChain (Fin.snoc cuts cut) u w (Fin.snoc edges edge) ↔
      MonkChain cuts u z edges ∧ MonkStep cut z edge ∧ w = z * Equiv.swap edge.1 edge.2 := by
  let z := monkPathVertex u edges m
  have hend : monkPathVertex u (Fin.snoc edges edge) (m + 1) =
      z * Equiv.swap edge.1 edge.2 := by
    change monkPathVertex u (Fin.snoc edges edge) ((Fin.last m).val + 1) = _
    rw [monkPathVertex_succ _ _ (Fin.last m), Fin.snoc_last, Fin.val_last]
    rw [monkPathVertex_snoc_prefix u edges edge m le_rfl]
  constructor
  · intro h
    refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
    · intro i
      have he := h.2 i.castSucc
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc,
        monkPathVertex_snoc_prefix u edges edge i.val i.isLt.le] using he
    · have he := h.2 (Fin.last m)
      simpa only [Fin.snoc_last, Fin.val_last,
        monkPathVertex_snoc_prefix u edges edge m le_rfl] using he
    · exact h.1.symm.trans hend
  · rintro ⟨hprefix, hstep, hfinal⟩
    refine ⟨hend.trans hfinal.symm, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last, Fin.val_last,
        monkPathVertex_snoc_prefix u edges edge m le_rfl] using hstep
    · simpa only [Fin.snoc_castSucc, Fin.val_castSucc,
        monkPathVertex_snoc_prefix u edges edge j.val j.isLt.le] using hprefix.2 j

private abbrev predecessorFiber {n m : ℕ} (cut : Fin (n - 1)) (cuts : Fin m → Fin (n - 1))
    (u w z : Equiv.Perm (Fin n)) : Type :=
  {edges : Fin m → Fin n × Fin n // MonkChain cuts u z edges ∧ MonkCover cut z w}

private theorem predecessorFiber_heq {n m : ℕ} {cut : Fin (n - 1)} {cuts : Fin m → Fin (n - 1)}
    {u w x y : Equiv.Perm (Fin n)} {a : predecessorFiber cut cuts u w x}
    {b : predecessorFiber cut cuts u w y} (hxy : x = y) (h : a.val = b.val) : HEq a b := by
  subst y
  exact heq_of_eq (Subtype.ext h)

private def decomposeLast {n m : ℕ} (cut : Fin (n - 1)) (cuts : Fin m → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) :
    {edges : Fin (m + 1) → Fin n × Fin n // MonkChain (Fin.snoc cuts cut) u w edges} ≃
      Σ z : Equiv.Perm (Fin n), predecessorFiber cut cuts u w z := by
  let Chain := {edges : Fin (m + 1) → Fin n × Fin n // MonkChain (Fin.snoc cuts cut) u w edges}
  let split : Chain → Σ z : Equiv.Perm (Fin n), predecessorFiber cut cuts u w z := fun chain =>
    let edges := Fin.init chain.val
    let edge := chain.val (Fin.last m)
    let z := monkPathVertex u edges m
    have hc : MonkChain (Fin.snoc cuts cut) u w (Fin.snoc edges edge) :=
      (Fin.snoc_init_self (q := chain.val)).symm ▸ chain.property
    have hp := (monkChain_snoc_iff cut cuts u w edge edges).mp hc
    ⟨z, ⟨edges, hp.1, ⟨edge, hp.2.1, hp.2.2⟩⟩⟩
  apply Equiv.ofBijective split
  constructor
  · intro a b h
    apply Subtype.ext
    have hz : (split a).1 = (split b).1 := congrArg Sigma.fst h
    have hinit : Fin.init a.val = Fin.init b.val := by
      exact congrArg (fun k => (k.2.val : Fin m → Fin n × Fin n)) h
    have ha := (monkChain_snoc_iff cut cuts u w (a.val (Fin.last m)) (Fin.init a.val)).mp
      ((Fin.snoc_init_self (q := a.val)).symm ▸ a.property)
    have hb := (monkChain_snoc_iff cut cuts u w (b.val (Fin.last m)) (Fin.init b.val)).mp
      ((Fin.snoc_init_self (q := b.val)).symm ▸ b.property)
    change monkPathVertex u (Fin.init a.val) m = monkPathVertex u (Fin.init b.val) m at hz
    rw [← hz] at hb
    have hlast := MonkCover.unique_edge ha.2.1 hb.2.1 ha.2.2 hb.2.2
    rw [← Fin.snoc_init_self (q := a.val), ← Fin.snoc_init_self (q := b.val)]
    rw [hinit, hlast]
  · rintro ⟨z, fiber⟩
    obtain ⟨edge, hstep, hw⟩ := fiber.property.2
    have hz : monkPathVertex u fiber.val m = z := fiber.property.1.1
    have hp : MonkChain cuts u (monkPathVertex u fiber.val m) fiber.val := by
      rw [hz]
      exact fiber.property.1
    rw [← hz] at hstep hw
    let chain : Chain := ⟨Fin.snoc fiber.val edge,
      (monkChain_snoc_iff cut cuts u w edge fiber.val).mpr ⟨hp, hstep, hw⟩⟩
    have hinit : Fin.init chain.val = fiber.val := by
      exact Fin.init_snoc (α := fun _ : Fin (m + 1) => Fin n × Fin n) edge fiber.val
    have heq : (split chain).1 = z := by
      change monkPathVertex u (Fin.init chain.val) m = z
      rw [hinit, hz]
    exact ⟨chain, Sigma.ext heq (predecessorFiber_heq heq hinit)⟩

private theorem card_predecessorFiber {n m : ℕ} (cut : Fin (n - 1)) (cuts : Fin m → Fin (n - 1))
    (u w z : Equiv.Perm (Fin n)) :
    Nat.card (predecessorFiber cut cuts u w z) =
      if MonkCover cut z w then
        Nat.card {edges : Fin m → Fin n × Fin n // MonkChain cuts u z edges}
      else 0 := by
  by_cases h : MonkCover cut z w
  · rw [ite_eq_left h]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun edges => and_iff_left h
  · rw [ite_eq_right h]
    apply Finite.card_eq_zero_iff.mpr
    exact ⟨fun k => h k.property.2⟩

/-- The count of extended chains is the sum over predecessors with an admissible final cover. -/
theorem card_monkChain_snoc {n m : ℕ} (cut : Fin (n - 1)) (cuts : Fin m → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) :
    Nat.card {edges : Fin (m + 1) → Fin n × Fin n // MonkChain (Fin.snoc cuts cut) u w edges} =
      ∑ z : Equiv.Perm (Fin n), if MonkCover cut z w then
        Nat.card {edges : Fin m → Fin n × Fin n // MonkChain cuts u z edges}
      else 0 := by
  rw [Nat.card_congr (decomposeLast cut cuts u w), Nat.card_sigma]
  exact Finset.sum_congr rfl (fun z _ => card_predecessorFiber cut cuts u w z)

end SchubertIntersections
