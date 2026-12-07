import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.QuotientList

/-! # Tests selection, candidate bank: unit degree drops in decreasing degree order -/

namespace PolynomialSystems

/-- An adjacent pair in the remainder chain emits its lower degree exactly for a drop of one. -/
def candDropDegrees : List ℕ → List ℕ
  | left :: right :: tail =>
      (if left = right + 1 then [right] else []) ++ candDropDegrees (right :: tail)
  | _ => []

/-- Whenever consecutive degrees are both present they must be adjacent in the strictly decreasing
chain. -/
theorem candDropDegrees_mask (mask : ℕ → Bool) (bound : ℕ) :
    candDropDegrees ((List.range (bound + 1)).reverse.filter mask) =
      (List.range bound).reverse.filter (fun j => mask (j + 1) && mask j) := by
  induction bound with
  | zero =>
    simp only [show List.range (0 + 1) = [0] from rfl, List.reverse_singleton, List.range_zero,
      List.reverse_nil, List.filter_nil, List.filter_cons]
    cases mask 0 <;> rfl
  | succ n ih =>
    let L := (List.range (n + 1)).reverse.filter mask
    have left : ((List.range (n + 1 + 1)).reverse.filter mask) =
        if mask (n + 1) then (n + 1) :: L else L := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.filter_cons]
    have right : (List.range (n + 1)).reverse.filter (fun j => mask (j + 1) && mask j) =
        if mask (n + 1) && mask n
        then n :: (List.range n).reverse.filter (fun j => mask (j + 1) && mask j)
        else (List.range n).reverse.filter (fun j => mask (j + 1) && mask j) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.filter_cons]
    have atN : L = if mask n then n :: (List.range n).reverse.filter mask else (List.range
      n).reverse.filter mask := by
      unfold L
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.filter_cons]
    change candDropDegrees L = _ at ih
    rw [left, right, ← ih]
    cases upper : mask (n + 1)
    · rfl
    · cases last : mask n
      · simp only [Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
        cases rows : L with
        | nil => rfl
        | cons b rest =>
          have valid : mask b = true := by
            have h : b ∈ L := rows ▸ List.mem_cons_self
            exact (List.mem_filter.mp h).2
          have hneq : b ≠ n := fun e => by rw [e, last] at valid; contradiction
          have drop : n + 1 ≠ b + 1 := fun h => hneq (by omega)
          rw [candDropDegrees, ite_eq_right drop, List.nil_append]
      · simp only [Bool.true_and, ite_true]
        have eq : L = n :: (List.range n).reverse.filter mask := by rw [atN, last, ite_eq_left rfl]
        rw [eq, candDropDegrees, ite_eq_left rfl]
        rfl

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
private theorem candRootsFromAdjacentRows (row : ℕ → K[X]) (degrees : List ℕ)
    (h : ∀ j ∈ degrees, (row j).natDegree = j) :
    rootsFromAdjacentRows (degrees.map row) = (candDropDegrees degrees).flatMap
      fun j => (determinantLinearQuotientRoot (row (j + 1)) (row j)).toList := by
  cases degrees with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have ha := h a List.mem_cons_self
      have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
      have HE : (determinantLinearQuotientRoot (row a) (row b)).toList =
          (if a = b + 1 then [b] else []).flatMap
            (fun j => (determinantLinearQuotientRoot (row (j + 1)) (row j)).toList) := by
        by_cases hab : a = b + 1
        · rw [ite_eq_left hab, hab, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        · have h' : ¬ (row a).natDegree = (row b).natDegree + 1 := by rwa [ha, hb]
          rw [ite_eq_right hab, List.flatMap_nil, determinantLinearQuotientRoot, dite_eq_right h']
          rfl
      simp only [List.map_cons, rootsFromAdjacentRows, candDropDegrees, List.flatMap_append]
      rw [HE]
      congr 1
      exact candRootsFromAdjacentRows row (b :: tail)
        (fun j hj => h j (List.mem_cons_of_mem _ hj))
termination_by degrees.length

/-- In decreasing degree order, a pair of simultaneous flags identifies exactly a linear
quotient. -/
theorem candQuotientRoots_degreeMask {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree) :
    let flag := sturmDegreeMask p q
    let row := fun j => if j = p.natDegree then normalize p else remainderMonicPolynomial p q j
    determinantLinearQuotientRoots p q =
      ((List.range p.natDegree).reverse.filter (fun j => flag (j + 1) && flag j)).flatMap
        (fun j => (determinantLinearQuotientRoot (row (j + 1)) (row j)).toList) := by
  intro flag row
  have degree (j : ℕ) (hj : j ∈ sturmDegreeList p q) : (row j).natDegree = j := by
    have hf : flag j = true := (List.mem_filter.mp hj).2
    by_cases h : j = p.natDegree
    · dsimp only [row]
      rw [ite_eq_left h, natDegree_normalize, h]
    · rcases (sturmDegreeMask_spec_general hp hq hdeg j).mp hf with ⟨r, hr, he⟩
      have hlow : j ≤ q.natDegree := by
        rcases sturmSeq_degree_eq_or_le hp hq hr with eh | eh
        · exact False.elim (h (he.symm.trans eh))
        · exact he ▸ eh
      have nonsingular : (remainderSylvesterMatrix p q j).det ≠ 0 :=
        (remainderDet_ne_zero_iff_sturmDegree hq hdeg hlow).mpr ⟨r, hr, he⟩
      dsimp only [row]
      rw [ite_eq_right h]
      exact (remainderMonicPolynomial_isMonicOfDegree (lt_of_le_of_lt hlow hdeg) hlow
        nonsingular).natDegree_eq
  rw [determinantLinearQuotientRoots, ite_eq_right (not_or.mpr ⟨hq, not_not.mpr hdeg⟩)]
  change rootsFromAdjacentRows ((sturmDegreeList p q).map row) = _
  rw [candRootsFromAdjacentRows row _ degree]
  change (candDropDegrees ((List.range (p.natDegree + 1)).reverse.filter flag)).flatMap _ = _
  rw [candDropDegrees_mask]

end PolynomialSystems
