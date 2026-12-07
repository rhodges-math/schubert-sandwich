import SchubertSandwich.RealAlgebraicSets.Roadmaps.ActiveConstraintField
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PolynomialGradients
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SymbolicCoefficientBlocks
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula

/-! # First-order rank of the active polynomial constraints -/

namespace RealAlgebraicSets

open MvPolynomial PolynomialSystems OrderedPolynomialFormula

variable {m n E I : ℕ}

/-- Evaluate the differential in the point block against a direction. -/
noncomputable def polynomialDirectionalValue {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin (m + n)) ℤ) (z : Fin (m + n) → K) (v : Fin n → K) : K :=
  ∑ i : Fin n, eval₂Hom (Int.castRingHom K) z (pderiv (prependedIndex m n i) p) * v i

private noncomputable def directionalWithSlots {d : ℕ}
    (p : MvPolynomial (Fin (m + n)) ℤ)
    (point : Fin (m + n) → Fin d) (direction : Fin n → Fin d) :
    MvPolynomial (Fin d) ℤ :=
  ∑ i : Fin n, rename point (pderiv (prependedIndex m n i) p) * X (direction i)

private theorem eval_directionalWithSlots {K : Type*} [CommRing K] {d : ℕ}
    (p : MvPolynomial (Fin (m + n)) ℤ)
    (point : Fin (m + n) → Fin d) (direction : Fin n → Fin d) (v : Fin d → K) :
    eval₂Hom (Int.castRingHom K) v (directionalWithSlots p point direction) =
      polynomialDirectionalValue p (v ∘ point) (v ∘ direction) := by
  simp only [directionalWithSlots, map_sum, map_mul, eval₂Hom_rename, eval₂Hom_X',
    polynomialDirectionalValue, Function.comp_apply]

private noncomputable def polynomialEqual {d : ℕ} (p q : MvPolynomial (Fin d) ℤ) :
    OrderedPolynomialFormula d :=
  .quantifierFree (.test .eq (p - q))

private theorem holds_polynomialEqual {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (p q : MvPolynomial (Fin d) ℤ) (z : Fin d → K) :
    (polynomialEqual p q).holds z ↔
      eval₂Hom (Int.castRingHom K) z p = eval₂Hom (Int.castRingHom K) z q := by
  change eval₂Hom (Int.castRingHom K) z (p - q) = 0 ↔ _
  rw [map_sub, sub_eq_zero]

private def implies {d : ℕ} (f g : OrderedPolynomialFormula d) : OrderedPolynomialFormula d :=
  .disj (.neg f) g

private theorem holds_implies {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (f g : OrderedPolynomialFormula d) (z : Fin d → K) :
    (implies f g).holds z ↔ (f.holds z → g.holds z) := by
  classical
  change (¬f.holds z ∨ g.holds z) ↔ _
  tauto

/-- The level functional and the active constraints jointly attain
every target in the field. -/
noncomputable def regularActivePolynomialFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ) :
    OrderedPolynomialFormula (m + n) :=
  let d := m + n
  let beforeDirection := originalIndex (d + 1 + E + I) n
  let beforeIneq := beforeDirection ∘ originalIndex (d + 1 + E) I
  let beforeEq := beforeIneq ∘ originalIndex (d + 1) E
  let point := beforeEq ∘ Fin.succ
  let direction := prependedIndex (d + 1 + E + I) n
  let t := beforeEq 0
  let a := beforeIneq ∘ prependedIndex (d + 1) E
  let b := beforeDirection ∘ prependedIndex (d + 1 + E) I
  let level := polynomialEqual (directionalWithSlots g point direction) (X t)
  let eqs := allFin E fun i => polynomialEqual (directionalWithSlots (p i) point direction)
    (X (a i))
  let ineqs := allFin I fun i => implies (polynomialEqual (rename point (q i)) 0)
    (polynomialEqual (directionalWithSlots (q i) point direction) (X (b i)))
  .forall' (.forallBlock E (.forallBlock I (.existsBlock n (.conj level (.conj eqs ineqs)))))

/-- The rank formula describes surjectivity of the active differentials. -/
theorem holds_regularActivePolynomialFormula {K : Type*} [Field K] [LinearOrder K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (z : Fin (m + n) → K) :
    (regularActivePolynomialFormula p q g).holds z ↔
      ∀ (t : K) (a : Fin E → K) (b : Fin I → K), ∃ v : Fin n → K,
        polynomialDirectionalValue g z v = t ∧
          (∀ i, polynomialDirectionalValue (p i) z v = a i) ∧
          ∀ j, eval₂Hom (Int.castRingHom K) z (q j) = 0 → polynomialDirectionalValue (q j) z v =
            b j := by
  let d := m + n
  let bDir := originalIndex (d + 1 + E + I) n
  let bI := bDir ∘ originalIndex (d + 1 + E) I
  let bE := bI ∘ originalIndex (d + 1) E
  let point := bE ∘ Fin.succ
  let direction := prependedIndex (d + 1 + E + I) n
  let tIdx := bE 0
  let aIdx := bI ∘ prependedIndex (d + 1) E
  let bIdx := bDir ∘ prependedIndex (d + 1 + E) I
  let env (t : K) (a : Fin E → K) (b : Fin I → K) (v : Fin n → K) :
      Fin (d + 1 + E + I + n) → K :=
    prependVector (prependVector (prependVector (Fin.cons t z) E a) I b) n v
  have hpoint (t : K) (a : Fin E → K) (b : Fin I → K) (v : Fin n → K) : env t a b v ∘ point =
    z := by
    funext j
    simp [env, point, bE, bI, bDir, d, Function.comp_apply]
  have ht (t : K) (a : Fin E → K) (b : Fin I → K) (v : Fin n → K) : env t a b v tIdx = t := by
    simp [env, tIdx, bE, bI, bDir, d, Function.comp_apply]
  have ha (t : K) (a : Fin E → K) (b : Fin I → K) (v : Fin n → K) (j : Fin E) :
      env t a b v (aIdx j) = a j := by
    simp [env, aIdx, bI, bDir, d, Function.comp_apply]
  have hb (t : K) (a : Fin E → K) (b : Fin I → K) (v : Fin n → K) (j : Fin I) :
      env t a b v (bIdx j) = b j := by
    simp [env, bIdx, bDir, d, Function.comp_apply]
  have hv (t : K) (a : Fin E → K) (b : Fin I → K) (v : Fin n → K) : env t a b v ∘ direction = v :=
    funext fun i => prependVector_prependedIndex _ _ _ _
  simp only [env, point, tIdx, aIdx, bIdx, bE, bI, bDir, d, direction] at hpoint ht ha hb hv
  simp only [regularActivePolynomialFormula, holds, holds_forallBlock, holds_existsBlock,
    holds_allFin,
    holds_polynomialEqual, holds_implies, eval_directionalWithSlots, eval₂Hom_X', eval₂Hom_rename,
    hpoint, ht, ha, hb, hv, map_zero]

private theorem fderiv_specialized_polynomial (p : MvPolynomial (Fin (m + n)) ℤ)
    (c : Fin m → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y => eval y (specializeCoefficientBlock c p)) x v =
      polynomialDirectionalValue p (prependVector c n x) v := by
  rw [fderiv_eval_mvPolynomial_apply]
  simp only [polynomialDirectionalValue, ← specializeCoefficientBlock_pderiv,
    eval_specializeCoefficientBlock]

/-- The real rank formula states exactly the analytic regularity used
in the regular-band flow. -/
theorem regularActiveLevel_iff_polynomialFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (c : Fin m → ℝ) (x : Fin n → ℝ) :
    RegularActiveLevel (fun i y => eval y (specializeCoefficientBlock c (p i)))
      (fun j y => eval y (specializeCoefficientBlock c (q j)))
      (fun y => eval y (specializeCoefficientBlock c g)) x ↔
      (regularActivePolynomialFormula p q g).holds (prependVector c n x) := by
  have hdiff (a : MvPolynomial (Fin (m + n)) ℤ) : DifferentiableAt ℝ
      (fun y => eval y (specializeCoefficientBlock c a)) x :=
    (contDiff_eval_mvPolynomial (specializeCoefficientBlock c a)
      (s := 1)).differentiable one_ne_zero x
  rw [regularActiveLevel_iff_forall_targets _ _ _ _ (fun i => hdiff (p i)) (fun j => hdiff (q j))
    (hdiff g),
    holds_regularActivePolynomialFormula]
  simp only [fderiv_specialized_polynomial]
  simp only [eval_specializeCoefficientBlock]

end RealAlgebraicSets
