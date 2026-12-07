import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.PaddedTree
import Mathlib.Data.List.GetD

/-! # Read the children of a single slot in a padded binary layer -/

namespace PolynomialSystems

/-- The two child slots of each parent are consecutive. -/
def pairedChild {A : Type*} (children : A → A × A) (node : A) (side : Fin 2) : A :=
  if side.val = 0 then (children node).1 else (children node).2

private theorem getD_flatMapChildren {A : Type*} (children : A → A × A)
    (nodes : List A) (i : ℕ) (side : Fin 2) (h : i < nodes.length) (default : A) :
    (nodes.flatMap fun node => [(children node).1, (children node).2]).getD
      (2 * i + side.val) default = pairedChild children (nodes.getD i default) side := by
  induction nodes generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons node tail ih =>
    cases i with
    | zero =>
      have he : side.val = 0 ∨ side.val = 1 := by have hs := side.isLt; omega
      rcases he with he | he <;>
        simp [List.flatMap_cons, pairedChild, he]
    | succ i =>
      have hi : i < tail.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using h
      have he : 2 * (i + 1) + side.val = (2 * i + side.val) + 1 + 1 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, he,
        List.getD_cons_succ]
      exact ih i hi

/-- The next layer's child address is twice the parent address plus one side bit. -/
theorem paddedBinaryLayer_getD_child {A : Type*} (children : A → A × A)
    (root default : A) (level index : ℕ) (h : index < 2 ^ level) (side : Fin 2) :
    (paddedBinaryLayer children root (level + 1)).getD (2 * index + side.val) default =
      pairedChild children ((paddedBinaryLayer children root level).getD index default) side := by
  rw [paddedBinaryLayer_succ]
  exact getD_flatMapChildren children _ index side (by rwa [paddedBinaryLayer_length]) default

/-- A fixed layer includes its number of active leaves in its type. -/
def paddedBinaryNode {A : Type*} (children : A → A × A) (root : A)
    (level : ℕ) (index : Fin (2 ^ level)) : A :=
  (paddedBinaryLayer children root level).getD index.val root

/-- At depth zero, the tree node at the sole address is the root. -/
@[simp] theorem paddedBinaryNode_zero {A : Type*} (children : A → A × A)
    (root : A) (index : Fin (2 ^ (0 : ℕ))) :
    paddedBinaryNode children root 0 index = root := by
  have h : index.val = 0 := by have e := index.isLt; simp only [pow_zero] at e; omega
  simp only [paddedBinaryNode, paddedBinaryLayer, h, List.getD_cons_zero]

/-- The bounded address decomposes by the same quotient and remainder used by the wiring. -/
theorem paddedBinaryNode_succ {A : Type*} (children : A → A × A)
    (root : A) (level : ℕ) (index : Fin (2 ^ (level + 1))) :
    paddedBinaryNode children root (level + 1) index =
      pairedChild children (paddedBinaryNode children root level
        ⟨index.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
          simpa only [pow_succ] using index.isLt)⟩)
        ⟨index.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  have h := paddedBinaryLayer_getD_child children root root level (index.val / 2)
    ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using index.isLt))
    ⟨index.val % 2, Nat.mod_lt _ (by decide)⟩
  have e : 2 * (index.val / 2) + index.val % 2 = index.val := by
    rw [Nat.add_comm, Nat.mod_add_div]
  change (paddedBinaryLayer children root (level + 1)).getD (2 * (index.val / 2) + index.val % 2)
    root = _ at h
  rw [e] at h
  exact h

end PolynomialSystems
