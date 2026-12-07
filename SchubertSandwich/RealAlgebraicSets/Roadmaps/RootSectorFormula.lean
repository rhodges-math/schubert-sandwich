import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiberProgramFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RootSectors

/-! # Definable sectors and section points for a fiber root program -/

namespace PolynomialSystems.CoefficientProgram

open MvPolynomial OrderedPolynomialFormula RealAlgebraicSets

variable {m D r : ℕ}

private noncomputable def auxiliaryRoot (P : CoefficientProgram m D) (i : ℕ) :
    OrderedPolynomialFormula (m + 1 + 1) :=
  (P.rootFormula.selectRootOrdinal i).rename (Fin.cons 0 (Fin.succ ∘ Fin.succ))

private theorem holds_auxiliaryRoot {K : Type*} [Field K] [LinearOrder K]
    (P : CoefficientProgram m D) (i : ℕ) (x : Fin m → K) (t u : K) :
    (auxiliaryRoot P i).holds (Fin.cons u (Fin.cons t x)) ↔
      (P.rootFormula.selectRootOrdinal i).holds (Fin.cons u x) := by
  rw [auxiliaryRoot, rename_holds]
  have he : Fin.cons u (Fin.cons t x) ∘ Fin.cons 0 (Fin.succ ∘ Fin.succ) = Fin.cons u x := by
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · simp
    · simp [Function.comp_apply]
  rw [he]

/-- The ordinate is on the prescribed side of each ordered root. -/
noncomputable def rootSectorFormula (P : CoefficientProgram m D) (a : Fin (r + 1)) :
    OrderedPolynomialFormula (m + 1) :=
  .allFin r fun i => .exists' (.conj (auxiliaryRoot P i.val)
    (if i.val < a.val then coordinateLt 0 1 else coordinateLt 1 0))

/-- The ordinal tests give the sector of the fixed root enumeration. -/
theorem holds_rootSectorFormula {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : CoefficientProgram m D) (x : Fin m → K) (R : Fin r → K)
    (hR : ∀ i u, (P.rootFormula.selectRootOrdinal i.val).holds (Fin.cons u x) ↔ R i = u)
    (a : Fin (r + 1)) (t : K) :
    (P.rootSectorFormula a).holds (Fin.cons t x) ↔ t ∈ rootSector R a := by
  have h (i : Fin r) :
      (∃ u : K, (auxiliaryRoot P i.val).holds (Fin.cons u (Fin.cons t x)) ∧
        (if i.val < a.val then coordinateLt 0 1 else coordinateLt 1 0).holds
          (Fin.cons u (Fin.cons t x))) ↔
        if i.val < a.val then R i < t else t < R i := by
    by_cases hi : i.val < a.val
    · simp only [hi, ite_true, holds_auxiliaryRoot, hR, holds_coordinateLt, Fin.cons_zero,
        Fin.cons_one]
      exact ⟨fun ⟨u, hu, ht⟩ => hu.symm ▸ ht, fun ht => ⟨R i, rfl, ht⟩⟩
    · simp only [hi, ite_false, holds_auxiliaryRoot, hR, holds_coordinateLt, Fin.cons_zero,
        Fin.cons_one]
      exact ⟨fun ⟨u, hu, ht⟩ => hu.symm ▸ ht, fun ht => ⟨R i, rfl, ht⟩⟩
  simp only [rootSectorFormula, holds_allFin, holds, h]
  constructor
  · intro hf
    exact ⟨fun i hi => by simpa only [hi, ite_true] using hf i,
      fun i hi => by simpa only [not_lt_of_ge hi, ite_false] using hf i⟩
  · intro h i
    by_cases hi : i.val < a.val
    · simpa only [hi, ite_true] using h.1 i hi
    · simpa only [hi, ite_false] using h.2 i (le_of_not_gt hi)

private noncomputable def rootOffset (P : CoefficientProgram m D) (i : ℕ) (offset : ℤ) :
    OrderedPolynomialFormula (m + 1) :=
  .exists' (.conj (auxiliaryRoot P i) (.quantifierFree (.test .eq (X 1 - (X 0 + C offset)))))

private theorem holds_rootOffset {K : Type*} [Field K] [LinearOrder K]
    (P : CoefficientProgram m D) (x : Fin m → K) {i : ℕ} {u : K}
    (hR : ∀ v, (P.rootFormula.selectRootOrdinal i).holds (Fin.cons v x) ↔ u = v)
    (offset : ℤ) (t : K) :
    (rootOffset P i offset).holds (Fin.cons t x) ↔ t = u + (offset : K) := by
  simp only [rootOffset, holds, holds_auxiliaryRoot, hR, PolynomialSignTree.holds, signTestInField,
    eval₂_subtraction, eval₂_add, eval₂_X, eval₂_C, Int.coe_castRingHom, Fin.cons_one,
    Fin.cons_zero, sub_eq_zero]
  exact ⟨fun ⟨v, hv, ht⟩ => hv.symm ▸ ht, fun ht => ⟨u, rfl, ht⟩⟩

private noncomputable def rootMidpoint (P : CoefficientProgram m D) (i j : ℕ) :
    OrderedPolynomialFormula (m + 1) :=
  let tail : Fin m → Fin (m + 1 + 1 + 1) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  let low := (P.rootFormula.selectRootOrdinal i).rename (Fin.cons 1 tail)
  let high := (P.rootFormula.selectRootOrdinal j).rename (Fin.cons 0 tail)
  .exists' (.exists' (.conj low (.conj high
    (.quantifierFree (.test .eq (2 * X 2 - (X 0 + X 1)))))))

private theorem holds_rootMidpoint {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : CoefficientProgram m D) (x : Fin m → K) {i j : ℕ} {u v : K}
    (hL : ∀ w, (P.rootFormula.selectRootOrdinal i).holds (Fin.cons w x) ↔ u = w)
    (hH : ∀ w, (P.rootFormula.selectRootOrdinal j).holds (Fin.cons w x) ↔ v = w)
    (t : K) :
    (rootMidpoint P i j).holds (Fin.cons t x) ↔ t = (u + v) / 2 := by
  let tail : Fin m → Fin (m + 1 + 1 + 1) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  let env (l h : K) : Fin (m + 1 + 1 + 1) → K := Fin.cons h (Fin.cons l (Fin.cons t x))
  have hl (l h : K) : env l h ∘ Fin.cons 1 tail = Fin.cons l x := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [env, tail, Function.comp_apply]
  have hh (l h : K) : env l h ∘ Fin.cons 0 tail = Fin.cons h x := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [env, tail, Function.comp_apply]
  have ht (l h : K) : env l h 2 = t := rfl
  have htest (l h : K) :
      (PolynomialSignTree.test .eq (2 * X 2 - (X 0 + X 1))).holds (env l h) ↔ 2 * t = h + l := by
    simp only [PolynomialSignTree.holds, signTestInField, eval₂_subtraction, eval₂_add, eval₂_mul,
      eval₂_X, MvPolynomial.eval₂_ofNat, ht, env, Fin.cons_zero, Fin.cons_one, sub_eq_zero]
  simp only [env, tail] at hl hh
  simp only [env] at htest
  simp only [rootMidpoint, holds, rename_holds, hl, hh, hL, hH, htest]
  constructor
  · rintro ⟨l, h, rfl, rfl, he⟩
    exact (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr (by linarith)
  · intro he
    refine ⟨u, v, rfl, rfl, ?_⟩
    linarith [(eq_div_iff (by norm_num : (2 : K) ≠ 0)).mp he]

/-- A formula selecting the sector's midpoint or unit-offset section. -/
noncomputable def rootSectorSectionFormula (P : CoefficientProgram m D) (a : Fin (r + 1)) :
    OrderedPolynomialFormula (m + 1) :=
  if a.val = 0 then
    if 0 < r then rootOffset P 0 (-1) else .quantifierFree (.test .eq (X 0))
  else
    if a.val < r then rootMidpoint P (a.val - 1) a.val else rootOffset P (a.val - 1) 1

/-- The section formula represents exactly the designated section point. -/
theorem holds_rootSectorSectionFormula {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : CoefficientProgram m D) (x : Fin m → K) (R : Fin r → K)
    (hR : ∀ i u, (P.rootFormula.selectRootOrdinal i.val).holds (Fin.cons u x) ↔ R i = u)
    (a : Fin (r + 1)) (t : K) :
    (P.rootSectorSectionFormula a).holds (Fin.cons t x) ↔ t = rootSectorSection R a := by
  unfold rootSectorSectionFormula rootSectorSection
  by_cases hz : a.val = 0
  · by_cases h : 0 < r
    · rw [ite_eq_left hz, dite_eq_left hz, ite_eq_left h, dite_eq_left h]
      simpa only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] using
        holds_rootOffset P x (hR ⟨0, h⟩) (-1) t
    · rw [ite_eq_left hz, dite_eq_left hz, ite_eq_right h, dite_eq_right h]
      simp [holds, PolynomialSignTree.holds, signTestInField]
  · let l : Fin r := ⟨a.val - 1, by omega⟩
    by_cases h : a.val < r
    · rw [ite_eq_right hz, dite_eq_right hz, ite_eq_left h, dite_eq_left h]
      exact holds_rootMidpoint P x (hR l) (hR ⟨a.val, h⟩) t
    · rw [ite_eq_right hz, dite_eq_right hz, ite_eq_right h, dite_eq_right h]
      simpa only [Int.cast_one] using holds_rootOffset P x (hR l) 1 t

end PolynomialSystems.CoefficientProgram
