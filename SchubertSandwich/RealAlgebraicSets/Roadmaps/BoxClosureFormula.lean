import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableClosedBounds

/-! # A formula describing membership in the closure of a fiber -/

namespace PolynomialSystems.OrderedPolynomialFormula

open MvPolynomial RealAlgebraicSets

variable {m n : ℕ}

/-- Test whether every positive box about the point meets the fiber. -/
noncomputable def boxClosureAt (F : OrderedPolynomialFormula (m + n)) :
    OrderedPolynomialFormula (m + n) :=
  let k := m + n + 1
  let old := originalIndex k n ∘ Fin.succ
  let base := old ∘ originalIndex m n
  let x := old ∘ prependedIndex m n
  let y := prependedIndex k n
  let r := originalIndex k n 0
  let fy := F.rename (prependVector base n y)
  .forall' (.disj (.neg (.quantifierFree (.test .gt (X 0))))
    (.existsBlock n (.conj fy (.quantifierFree (boxTests r y x)))))

/-- The closure test agrees with coordinate-box closure. -/
theorem holds_boxClosureAt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : OrderedPolynomialFormula (m + n)) (c : Fin m → K) (x : Fin n → K) :
    F.boxClosureAt.holds (prependVector c n x) ↔
      x ∈ boxClosure {y : Fin n → K | F.holds (prependVector c n y)} := by
  classical
  let k := m + n + 1
  let old := originalIndex k n ∘ Fin.succ
  let base := old ∘ originalIndex m n
  let xIdx := old ∘ prependedIndex m n
  let yIdx := prependedIndex k n
  let rIdx := originalIndex k n 0
  let env (r : K) (y : Fin n → K) := prependVector (Fin.cons r (prependVector c n x)) n y
  have hf (r : K) (y : Fin n → K) :
      env r y ∘ prependVector base n yIdx = prependVector c n y := by
    rw [← prependVector_comp]
    congr 1
    · funext i
      simp [env, k, old, base, Function.comp_apply]
    · funext i
      simp [env, k, yIdx]
  have hb (r : K) (y : Fin n → K) :
      (boxTests rIdx yIdx xIdx).holds (env r y) ↔ ∀ i, |y i - x i| < r := by
    rw [boxTests_holds]
    simp [env, rIdx, yIdx, xIdx, old, k, Function.comp_apply]
  simp only [env, base, yIdx, rIdx, xIdx, old, k] at hf hb
  unfold boxClosureAt boxClosure
  simp only [holds, PolynomialSignTree.holds, signTestInField, eval₂_X, Fin.cons_zero,
    holds_existsBlock, rename_holds, hf, hb, Set.mem_ofPred_eq]
  exact forall_congr' fun r => ⟨fun h hp => h.resolve_left (fun hn => hn hp),
    fun h => (Classical.em (0 < r)).elim (fun hp => Or.inr (h hp)) Or.inl⟩

/-- The first described set meets the closure of the second. -/
noncomputable def closureIncidence (F G : OrderedPolynomialFormula (m + n)) :
    OrderedPolynomialFormula m :=
  .existsBlock n (.conj F G.boxClosureAt)

/-- The incidence formula expresses a closure contact. -/
theorem holds_closureIncidence {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F G : OrderedPolynomialFormula (m + n)) (c : Fin m → K) :
    (closureIncidence F G).holds c ↔
      ({x : Fin n → K | F.holds (prependVector c n x)} ∩
        boxClosure {x : Fin n → K | G.holds (prependVector c n x)}).Nonempty := by
  rw [closureIncidence, holds_existsBlock]
  apply exists_congr
  intro x
  exact and_congr Iff.rfl (holds_boxClosureAt G c x)

end PolynomialSystems.OrderedPolynomialFormula
