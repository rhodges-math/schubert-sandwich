import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealImplicitPolynomial
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableRadii
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmUniversalTransfer
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealClosed

/-! # Transfer of local polynomial root persistence -/

namespace PolynomialSystems

open RealAlgebraicSets MvPolynomial Matrix

variable {p n : ℕ}

/-- The scalar polynomial whose value is the state Jacobian determinant. -/
noncomputable def stateJacobianDetPolynomial (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) :
    MvPolynomial (Fin (p + n)) ℤ :=
  (Matrix.of fun (i j : Fin n) => pderiv (prependedIndex p n j) (P i)).det

/-- Evaluate the Jacobian polynomial by evaluating its rows. -/
theorem eval₂Hom_stateJacobianDetPolynomial {K : Type*} [CommRing K]
    (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) (z : Fin (p + n) → K) :
    eval₂Hom (Int.castRingHom K) z (stateJacobianDetPolynomial P) =
      (stateJacobian (fun i => MvPolynomial.map (Int.castRingHom K) (P i)) z).det := by
  classical
  unfold stateJacobianDetPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, stateJacobian, pderiv_map]
  exact (eval_map _ _ _).symm

namespace OrderedPolynomialFormula

private noncomputable def zeroTest {d : ℕ} (q : MvPolynomial (Fin d) ℤ) :
    OrderedPolynomialFormula d := .quantifierFree (.test .eq q)

private theorem holds_zeroTest {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (q : MvPolynomial (Fin d) ℤ) (z : Fin d → K) :
    (zeroTest q).holds z ↔ eval₂Hom (Int.castRingHom K) z q = 0 := Iff.rfl

private def implies {d : ℕ} (f g : OrderedPolynomialFormula d) : OrderedPolynomialFormula d :=
  .disj (.neg f) g

private theorem holds_implies {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (f g : OrderedPolynomialFormula d) (z : Fin d → K) :
    (implies f g).holds z ↔ (f.holds z → g.holds z) := by
  classical
  change (¬f.holds z ∨ g.holds z) ↔ _
  tauto

private noncomputable def rootTest (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) :
    OrderedPolynomialFormula (p + n) :=
  allFin n fun i => zeroTest (P i)

private theorem holds_rootTest {K : Type*} [Field K] [LinearOrder K]
    (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) (z : Fin (p + n) → K) :
    (rootTest P).holds z ↔ ∀ i, eval₂Hom (Int.castRingHom K) z (P i) = 0 := by
  rw [rootTest, holds_allFin]
  exact forall_congr' fun i => holds_zeroTest (P i) z

private noncomputable def positive {d : ℕ} (i : Fin d) : OrderedPolynomialFormula d :=
  .quantifierFree (.test .gt (X i))

private theorem holds_positive {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (i : Fin d) (z : Fin d → K) : (positive i).holds z ↔ 0 < z i := by
  simp [positive, holds, PolynomialSignTree.holds, signTestInField]

private noncomputable def nearbyRootTestAt (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) :
    OrderedPolynomialFormula (p + n + 1 + 1) :=
  let d := p + n + 1 + 1
  let old := originalIndex d p
  let center := old ∘ Fin.succ ∘ Fin.succ
  let c' := prependedIndex d p
  let nearParam := .quantifierFree (boxTests (old 0) c' (center ∘ originalIndex p n))
  let old' := originalIndex (d + p) n
  let y := prependedIndex (d + p) n
  let nearState := .quantifierFree (boxTests (old' (old 1)) y (old' ∘ center ∘ prependedIndex p n))
  let test := (rootTest P).rename (prependVector (old' ∘ c') n y)
  (positive 0).conj (.forallBlock p (implies nearParam (.existsBlock n (.conj nearState test))))

private theorem holds_nearbyRootTestAt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) (c : Fin p → K) (x : Fin n → K) (r ε : K) :
    (nearbyRootTestAt P).holds (Fin.cons ε (Fin.cons r (prependVector c n x))) ↔
      0 < ε ∧ ∀ c' : Fin p → K, (∀ i, |c' i - c i| < ε) →
        ∃ y : Fin n → K, (∀ i, |y i - x i| < r) ∧
          ∀ i, eval₂Hom (Int.castRingHom K) (prependVector c' n y) (P i) = 0 := by
  let d := p + n + 1 + 1
  let old := originalIndex d p
  let center := old ∘ Fin.succ ∘ Fin.succ
  let cIdx := prependedIndex d p
  let old' := originalIndex (d + p) n
  let yIdx := prependedIndex (d + p) n
  let base (ε : K) : Fin d → K := Fin.cons ε (Fin.cons r (prependVector c n x))
  let mid (ε : K) (c' : Fin p → K) := prependVector (base ε) p c'
  let env (ε : K) (c' : Fin p → K) (y : Fin n → K) := prependVector (mid ε c') n y
  have hp (ε : K) (c' : Fin p → K) :
      (boxTests (old 0) cIdx (center ∘ originalIndex p n)).holds (mid ε c') ↔
        ∀ i, |c' i - c i| < ε := by
    rw [boxTests_holds]
    simp only [mid, old, cIdx, center, Function.comp_apply, prependVector_originalIndex,
      prependVector_prependedIndex, base, Fin.cons_succ, Fin.cons_zero]
  have hn (ε : K) (c' : Fin p → K) (y : Fin n → K) :
      (boxTests (old' (old 1)) yIdx (old' ∘ center ∘ prependedIndex p n)).holds (env ε c' y) ↔
        ∀ i, |y i - x i| < r := by
    rw [boxTests_holds]
    simp only [env, old', yIdx, center, mid, old, Function.comp_apply, prependVector_originalIndex,
      prependVector_prependedIndex, base, Fin.cons_succ, Fin.cons_one, Fin.cons_zero]
  have he (ε : K) (c' : Fin p → K) (y : Fin n → K) :
      env ε c' y ∘ prependVector (old' ∘ cIdx) n yIdx = prependVector c' n y := by
    rw [← prependVector_comp]
    congr 1
    · funext i
      simp [env, mid, old', cIdx]
    · funext i
      simp [env, yIdx]
  unfold nearbyRootTestAt
  simp only [holds, holds_positive, Fin.cons_zero, holds_forallBlock, holds_implies,
    holds_existsBlock,
    rename_holds]
  refine and_congr Iff.rfl (forall_congr' fun c' => ?_)
  refine (hp ε c').imp (exists_congr fun y => ?_)
  rw [he, holds_rootTest]
  exact (hn ε c' y).and Iff.rfl

private noncomputable def nearbyRootTest (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) :
    OrderedPolynomialFormula (p + n + 1) :=
  .exists' (nearbyRootTestAt P)

private theorem holds_nearbyRootTest {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) (c : Fin p → K) (x : Fin n → K) (r : K) :
    (nearbyRootTest P).holds (Fin.cons r (prependVector c n x)) ↔
      ∃ ε > 0, ∀ c' : Fin p → K, (∀ i, |c' i - c i| < ε) →
        ∃ y : Fin n → K, (∀ i, |y i - x i| < r) ∧
          ∀ i, eval₂Hom (Int.castRingHom K) (prependVector c' n y) (P i) = 0 :=
  exists_congr (holds_nearbyRootTestAt P c x r)

private noncomputable def rootPersistence (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) :
    OrderedPolynomialFormula (p + n + 1) :=
  let simple := (rootTest P).conj (.neg (zeroTest (stateJacobianDetPolynomial P)))
  implies (.conj (positive 0) (simple.rename Fin.succ)) (nearbyRootTest P)

private theorem holds_rootPersistence {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Fin n → MvPolynomial (Fin (p + n)) ℤ) (c : Fin p → K) (x : Fin n → K) (r : K) :
    (rootPersistence P).holds (Fin.cons r (prependVector c n x)) ↔
      let Q := fun i => MvPolynomial.map (Int.castRingHom K) (P i)
      0 < r ∧ (∀ i, eval (prependVector c n x) (Q i) = 0) ∧
        (stateJacobian Q (prependVector c n x)).det ≠ 0 →
      ∃ ε > 0, ∀ c' : Fin p → K, (∀ i, |c' i - c i| < ε) →
        ∃ y : Fin n → K, (∀ i, |y i - x i| < r) ∧
          ∀ i, eval (prependVector c' n y) (Q i) = 0 := by
  rw [rootPersistence, holds_implies, holds_nearbyRootTest]
  simp only [holds, holds_positive, Fin.cons_zero, rename_holds, Fin.cons_comp_succ, holds_rootTest,
    holds_zeroTest, eval₂Hom_stateJacobianDetPolynomial]
  simp only [eval_map]
  rfl

end OrderedPolynomialFormula

end PolynomialSystems
