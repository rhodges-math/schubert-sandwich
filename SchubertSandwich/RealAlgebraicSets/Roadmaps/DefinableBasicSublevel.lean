import SchubertSandwich.RealAlgebraicSets.Roadmaps.BasicCentralTrace
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmCoefficientParameters
import SchubertSandwich.PolynomialSystems.Roadmaps.AllSignAtoms

/-! # Definable sublevels of closed polynomial sets -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n E I : ℕ}

omit [IsStrictOrderedRing K] in
/-- A basic closed polynomial set and its strict or weak sublevels
have definable descriptions over the given ordered field. -/
theorem exists_definable_basic_height_test
    (P : Fin E → MvPolynomial (Fin n) K) (Q : Fin I → MvPolynomial (Fin n) K)
    (G : MvPolynomial (Fin n) K) (h : K) (test : SignTest) :
      ∃ T : PolynomiallyDefinableSet K n,
        T.points = {x ∈ basicPolynomialPoints P Q | signTestInField test (h - eval x G)} := by
  let p : Fin (E + I + 1) → MvPolynomial (Fin n) K := Fin.cons (C h - G) (Fin.append P Q)
  let tests : Fin (E + I + 1) → SignTest := Fin.cons test (Fin.append (fun _ : Fin E => .eq)
    (fun _ : Fin I => .ge))
  obtain ⟨T, hT⟩ := exists_parameterized_signFormula p tests (SignFormula.conjunctionAll (E +
    I + 1))
  refine ⟨T, ?_⟩
  ext x
  change x ∈ (T.mapParameters (RingHom.id K)).points ↔ x ∈ _
  rw [hT, SignFormula.conjunctionAll_holds]
  simp only [eval₂_id, mem_ofPred_eq, basicPolynomialPoints]
  constructor
  · intro hh
    have hG := hh 0
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩
    · simpa [p, tests, signTestInField] using hh (Fin.castAdd I i).succ
    · simpa [p, tests, signTestInField] using hh (Fin.natAdd E j).succ
    · simpa only [p, tests, Fin.cons_zero, map_sub, eval_C] using hG
  · rintro ⟨⟨hp, hq⟩, hG⟩
    apply Fin.cases
    · simpa only [p, tests, Fin.cons_zero, map_sub, eval_C] using hG
    · apply Fin.addCases
      · intro i
        simpa [p, tests, signTestInField] using hp i
      · intro j
        simpa [p, tests, signTestInField] using hq j

/-- Every basic closed polynomial set is closed in the box topology. -/
theorem boxClosed_basicPolynomialPoints (P : Fin E → MvPolynomial (Fin n) K)
    (Q : Fin I → MvPolynomial (Fin n) K) :
    boxClosure (basicPolynomialPoints P Q) ⊆ basicPolynomialPoints P Q := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  rw [boxClosure_eq_closure]
  have he : basicPolynomialPoints P Q =
      (⋂ i, (fun z => eval z (P i)) ⁻¹' {0}) ∩ ⋂ i, (fun z => eval z (Q i)) ⁻¹' Ici 0 := by
    ext x
    simp [basicPolynomialPoints]
  rw [he]
  exact ((isClosed_iInter fun i => isClosed_singleton.preimage (continuous_eval (P i))).inter
    (isClosed_iInter fun i => isClosed_Ici.preimage (continuous_eval (Q i)))).closure_subset

omit [IsStrictOrderedRing K] in
/-- The full basic polynomial set admits a definable description. -/
theorem exists_definable_basicPolynomialPoints (P : Fin E → MvPolynomial (Fin n) K)
    (Q : Fin I → MvPolynomial (Fin n) K) :
    ∃ S : PolynomiallyDefinableSet K n, S.points = basicPolynomialPoints P Q := by
  obtain ⟨S, hS⟩ := exists_definable_basic_height_test P Q 0 0 .eq
  exact ⟨S, by simpa [signTestInField] using hS⟩

/-- Closed sublevels of a basic closed polynomial set are definable. -/
theorem exists_definable_basic_closedSublevel (P : Fin E → MvPolynomial (Fin n) K)
    (Q : Fin I → MvPolynomial (Fin n) K) (G : MvPolynomial (Fin n) K) (a : K) :
    ∃ S : PolynomiallyDefinableSet K n, S.points = basicPolynomialPoints P Q ∩ (fun x =>
      eval x G) ⁻¹' Iic a := by
  obtain ⟨S, hS⟩ := exists_definable_basic_height_test P Q G a .ge
  refine ⟨S, ?_⟩
  change S.points = {x | x ∈ basicPolynomialPoints P Q ∧ eval x G ≤ a}
  simpa only [signTestInField, sub_nonneg] using hS

end RealAlgebraicSets
