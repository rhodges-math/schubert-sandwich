import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedRootOrdinals
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableSets

/-! # First-order formulas selecting a root by order -/

namespace PolynomialSystems

open MvPolynomial

namespace OrderedPolynomialFormula

/-- Conjoin all the formulas in a finite indexed family. -/
def allFin {n : ℕ} : (k : ℕ) → (Fin k → OrderedPolynomialFormula n) → OrderedPolynomialFormula n
  | 0, _ => .quantifierFree (.truth true)
  | k + 1, f => .conj (f 0) (allFin k (f ∘ Fin.succ))

/-- The finite conjunction holds precisely if every conjunct holds. -/
theorem holds_allFin {K : Type*} [Field K] [LinearOrder K] {n : ℕ}
    (x : Fin n → K) (k : ℕ) (f : Fin k → OrderedPolynomialFormula n) :
    (allFin k f).holds x ↔ ∀ i, (f i).holds x := by
  induction k with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ k ih =>
    rw [allFin, holds, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Disjoin all the formulas in a finite indexed family. -/
def anyFin {n : ℕ} (k : ℕ) (f : Fin k → OrderedPolynomialFormula n) : OrderedPolynomialFormula n :=
  .neg (allFin k (fun i => .neg (f i)))

/-- The finite disjunction holds precisely if at least one disjunct holds. -/
theorem holds_anyFin {K : Type*} [Field K] [LinearOrder K] {n : ℕ}
    (x : Fin n → K) (k : ℕ) (f : Fin k → OrderedPolynomialFormula n) :
    (anyFin k f).holds x ↔ ∃ i, (f i).holds x := by
  classical
  unfold anyFin
  rw [holds, holds_allFin]
  simp [holds]

/-- Test equality between two assigned coordinates. -/
noncomputable def coordinateEq {n : ℕ} (i j : Fin n) : OrderedPolynomialFormula n :=
  .quantifierFree (.test .eq (X i - X j))

/-- Equality of two assigned coordinates is equivalent to a zero difference. -/
theorem holds_coordinateEq {K : Type*} [Field K] [LinearOrder K] {n : ℕ}
    (x : Fin n → K) (i j : Fin n) : (coordinateEq i j).holds x ↔ x i = x j := by
  change MvPolynomial.eval₂ (Int.castRingHom K) x (X i - X j) = 0 ↔ _
  rw [eval₂_subtraction, eval₂_X, eval₂_X, sub_eq_zero]

/-- Test whether one assigned coordinate is strictly below another. -/
noncomputable def coordinateLt {n : ℕ} (i j : Fin n) : OrderedPolynomialFormula n :=
  .quantifierFree (.test .gt (X j - X i))

/-- Strict coordinate order agrees with positivity of the difference. -/
theorem holds_coordinateLt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (x : Fin n → K) (i j : Fin n) : (coordinateLt i j).holds x ↔ x i < x j := by
  change 0 < MvPolynomial.eval₂ (Int.castRingHom K) x (X j - X i) ↔ _
  rw [eval₂_subtraction, eval₂_X, eval₂_X, sub_pos]

/-- A formula for exactly `r` distinct roots below the first coordinate. -/
noncomputable def selectRootOrdinal {n : ℕ} (root : OrderedPolynomialFormula (n + 1)) (r : ℕ) :
    OrderedPolynomialFormula (n + 1) :=
  let base := originalIndex (n + 1) r
  let entries := prependedIndex (n + 1) r
  let parameter := base ∘ Fin.succ
  let x := base 0
  let enumerate := allFin r (fun i =>
    .conj (root.rename (Fin.cons (entries i) parameter)) (coordinateLt (entries i) x))
  let distinct := allFin r (fun i => allFin r (fun j =>
    if i = j then .quantifierFree (.truth true) else .neg (coordinateEq (entries i) (entries j))))
  let exhaust := .forall' (.disj
    (.neg (.conj (root.rename (Fin.cons 0 (Fin.succ ∘ parameter))) (coordinateLt 0 x.succ)))
    (anyFin r (fun i => coordinateEq (entries i).succ 0)))
  .conj root (.existsBlock r (.conj distinct (.conj enumerate exhaust)))

/-- The ordinal selector enumerates exactly the smaller roots. -/
theorem holds_selectRootOrdinal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (root : OrderedPolynomialFormula (n + 1)) (r : ℕ) (x : K) (params : Fin n → K) :
    (root.selectRootOrdinal r).holds (Fin.cons x params) ↔
      root.holds (Fin.cons x params) ∧ ∃ a : Fin r → K, Function.Injective a ∧
        (∀ i, root.holds (Fin.cons (a i) params) ∧ a i < x) ∧
        ∀ t, root.holds (Fin.cons t params) → t < x → ∃ i, a i = t := by
  classical
  let base := originalIndex (n + 1) r
  let entries := prependedIndex (n + 1) r
  let parameter := base ∘ Fin.succ
  let idx := base 0
  let env (a : Fin r → K) := prependVector (Fin.cons x params) r a
  have hentry (a : Fin r → K) (i : Fin r) : env a (entries i) = a i :=
    prependVector_prependedIndex _ _ _ _
  have hx (a : Fin r → K) : env a idx = x := prependVector_originalIndex _ _ _ _
  have hp (a : Fin r → K) : env a ∘ parameter = params := by
    funext i
    change env a (base i.succ) = params i
    exact prependVector_originalIndex _ _ _ _
  have hsub (a : Fin r → K) (t : K) (i : Fin (n + 1 + r)) :
      (Fin.cons t (env a) : Fin (n + 1 + r + 1) → K) i.succ = env a i := rfl
  have hroot (a : Fin r → K) (i : Fin r) :
      env a ∘ Fin.cons (entries i) parameter = Fin.cons (a i) params := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact hentry a i
    · exact congrFun (hp a) _
  have htest (a : Fin r → K) (t : K) :
      Fin.cons t (env a) ∘ Fin.cons 0 (Fin.succ ∘ parameter) = Fin.cons t params := by
    funext j
    refine Fin.cases rfl (fun _ => ?_) j
    exact congrFun (hp a) _
  unfold selectRootOrdinal
  rw [holds, holds_existsBlock]
  apply and_congr Iff.rfl
  apply exists_congr
  intro a
  change (allFin r _).holds (env a) ∧ (allFin r _).holds (env a) ∧
    (OrderedPolynomialFormula.forall' _).holds (env a) ↔ _
  apply and_congr
  · simp only [holds_allFin]
    constructor
    · intro h i j hij
      by_contra hne
      have hc := h i j
      rw [ite_eq_right hne, holds, holds_coordinateEq, hentry, hentry] at hc
      exact hc hij
    · intro h i j
      split
      · rfl
      · rename_i hne
        rw [holds, holds_coordinateEq, hentry, hentry]
        exact mt (h ·) hne
  · apply and_congr
    · simp only [holds_allFin, holds, rename_holds, holds_coordinateLt]
      apply forall_congr'
      intro i
      change (root.holds (env a ∘ Fin.cons (entries i) parameter) ∧ env a (entries i) < env a idx) ↔
        _
      rw [hroot, hentry, hx]
    · simp only [holds, rename_holds, holds_coordinateLt, hsub, holds_anyFin, holds_coordinateEq,
        Fin.cons_zero]
      change (∀ t : K, ¬(root.holds (Fin.cons t (env a) ∘ Fin.cons 0 (Fin.succ ∘ parameter)) ∧
        t < env a idx) ∨ ∃ i, env a (entries i) = t) ↔ _
      simp only [htest, hentry, hx]
      constructor
      · intro h t hroot' hlt
        exact (h t).resolve_left (fun hneg => hneg ⟨hroot', hlt⟩)
      · intro h t
        by_cases ht : root.holds (Fin.cons t params) ∧ t < x
        · exact Or.inr (h t ht.1 ht.2)
        · exact Or.inl ht

/-- For any root predicate, specifying a finite number of smaller roots
selects at most one root. -/
theorem eq_of_holds_selectRootOrdinal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (root : OrderedPolynomialFormula (n + 1)) (r : ℕ) {x y : K} (params : Fin n → K)
    (hx : (root.selectRootOrdinal r).holds (Fin.cons x params))
    (hy : (root.selectRootOrdinal r).holds (Fin.cons y params)) : x = y := by
  classical
  have hless {x y : K} (hlt : x < y)
      (hx : (root.selectRootOrdinal r).holds (Fin.cons x params))
      (hy : (root.selectRootOrdinal r).holds (Fin.cons y params)) : False := by
    obtain ⟨hx, a, ha, hax, _⟩ := (root.holds_selectRootOrdinal r x params).mp hx
    obtain ⟨_, b, _, _, hby⟩ := (root.holds_selectRootOrdinal r y params).mp hy
    choose f hf using fun i => hby (a i) (hax i).1 ((hax i).2.trans hlt)
    have hinj : Function.Injective f := by
      intro i j hij
      exact ha ((hf i).symm.trans (hij ▸ hf j))
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
    obtain ⟨j, hj⟩ := hby x hx hlt
    obtain ⟨i, rfl⟩ := hsurj j
    exact (lt_irrefl (a i)) ((hax i).2.trans_eq (hj.symm.trans (hf i)))
  rcases lt_trichotomy x y with h | h | h
  · exact (hless h hx hy).elim
  · exact h
  · exact (hless h hy hx).elim

end OrderedPolynomialFormula

end PolynomialSystems
