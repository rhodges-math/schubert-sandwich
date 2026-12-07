import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers
import SchubertSandwich.Permutations.Statistics.TranspositionCycles
import SchubertSandwich.Permutations.Statistics.TranspositionPrefixes

/-! # Cut-labeled saturated chains

A chain stores only its ordered transpositions. Its intermediate permutations are
computed by right multiplication, so the fields coincide with the bounded verifier data.
-/

namespace SchubertIntersections

open Schubert Schubert.FinPermutation

/-- Apply the first j transpositions of a fixed edge family to its initial permutation. -/
def monkPathVertex {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) (j : ℕ) : Equiv.Perm (Fin n) :=
  ((List.ofFn edges).take j).foldl (fun x e => x * Equiv.swap e.1 e.2) u

/-- A saturated path crosses the prescribed cut at each step and ends at the target. -/
def MonkChain {n m : ℕ} (cuts : Fin m → Fin (n - 1)) (u w : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) : Prop :=
  monkPathVertex u edges m = w ∧
    ∀ j : Fin m, MonkStep (cuts j) (monkPathVertex u edges j.val) (edges j)

/-- Ordered nonadjacent cuts have at least one unused position between successive simple swaps. -/
def SeparatedMonkCuts {n m : ℕ} (cuts : Fin m → Fin (n - 1)) : Prop :=
  ∀ i j : Fin m, i < j → (cuts i).val + 1 < (cuts j).val

/-- The path starts at its initial permutation. -/
@[simp] theorem monkPathVertex_zero {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) : monkPathVertex u edges 0 = u := by
  simp only [monkPathVertex, List.take_zero, List.foldl_nil]

/-- The next path vertex is right multiplication by the recorded transposition. -/
theorem monkPathVertex_succ {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) (j : Fin m) :
    monkPathVertex u edges (j.val + 1) =
      monkPathVertex u edges j.val * Equiv.swap (edges j).1 (edges j).2 := by
  have hj : j.val < (List.ofFn edges).length := by simp
  simp only [monkPathVertex, List.take_succ_eq_append_getElem hj, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getElem_ofFn]

/-- The complete path is its initial permutation times the ordered transposition product. -/
theorem monkPathVertex_product {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) :
    monkPathVertex u edges m = u * transpositionProduct edges := by
  have hlist (L : List (Fin n × Fin n)) (u : Equiv.Perm (Fin n)) :
      L.foldl (fun x e => x * Equiv.swap e.1 e.2) u =
        u * (L.map (fun e => Equiv.swap e.1 e.2)).prod := by
    induction L generalizing u with
    | nil => simp
    | cons e L ih => simp only [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]
  have htake : (List.ofFn edges).take m = List.ofFn edges :=
    List.take_of_length_le (by simp)
  rw [monkPathVertex, htake]
  simpa only [transpositionProduct, List.map_ofFn, Function.comp_def] using
    hlist (List.ofFn edges) u

/-- Each path vertex is its initial permutation times the corresponding swap prefix. -/
theorem monkPathVertex_prefix {n m : ℕ} (u : Equiv.Perm (Fin n))
    (edges : Fin m → Fin n × Fin n) (j : ℕ) :
    monkPathVertex u edges j = u * transpositionPrefix edges j := by
  have hlist (L : List (Fin n × Fin n)) (v : Equiv.Perm (Fin n)) :
      L.foldl (fun x e => x * Equiv.swap e.1 e.2) v =
        v * (L.map (fun e => Equiv.swap e.1 e.2)).prod := by
    induction L generalizing v with
    | nil => simp
    | cons e L ih => simp only [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]
  exact hlist ((List.ofFn edges).take j) u

/-- Each step of a chain is the corresponding crossing Bruhat cover. -/
theorem MonkChain.cover {n m : ℕ} {cuts : Fin m → Fin (n - 1)}
    {u w : Equiv.Perm (Fin n)} {edges : Fin m → Fin n × Fin n}
    (h : MonkChain cuts u w edges) (j : Fin m) :
    MonkCover (cuts j) (monkPathVertex u edges j.val) (monkPathVertex u edges (j.val + 1)) := by
  exact ⟨edges j, h.2 j, monkPathVertex_succ u edges j⟩

/-- Inversion length at every bounded vertex is its initial length plus the step index. -/
theorem MonkChain.length_vertex {n m : ℕ} {cuts : Fin m → Fin (n - 1)}
    {u w : Equiv.Perm (Fin n)} {edges : Fin m → Fin n × Fin n}
    (h : MonkChain cuts u w edges) (j : ℕ) (hj : j ≤ m) :
    length (monkPathVertex u edges j) = length u + j := by
  induction j with
  | zero => simp only [monkPathVertex_zero, Nat.add_zero]
  | succ j ih =>
    have hlt : j < m := by omega
    have hp := (h.cover ⟨j, hlt⟩).length
    change length (monkPathVertex u edges (j + 1)) =
      length (monkPathVertex u edges j) + 1 at hp
    have hpast := ih (by omega)
    omega

/-- The endpoint degree of any saturated chain is its initial degree plus its number of edges. -/
theorem MonkChain.length {n m : ℕ} {cuts : Fin m → Fin (n - 1)}
    {u w : Equiv.Perm (Fin n)} {edges : Fin m → Fin n × Fin n}
    (h : MonkChain cuts u w edges) : length w = length u + m := by
  simpa only [h.1] using h.length_vertex m le_rfl

/-- A zero-step chain is precisely equality of its endpoints. -/
theorem monkChain_zero_iff {n : ℕ} (cuts : Fin 0 → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) (edges : Fin 0 → Fin n × Fin n) :
    MonkChain cuts u w edges ↔ u = w := by
  simp [MonkChain]

end SchubertIntersections
