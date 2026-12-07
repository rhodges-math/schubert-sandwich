import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinablePolynomialMinima
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableSets

/-! # Minimization of a field polynomial on a definable set -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- A formula and a field polynomial can share one fixed parameter
block containing the parameters and all the coefficients. -/
theorem exists_joint_integer_parameter_formula (S : PolynomiallyDefinableSet K n)
    (G : MvPolynomial (Fin n) K) :
    ∃ m : ℕ, ∃ params : Fin m → K, ∃ F : OrderedPolynomialFormula (m + n),
      ∃ W : MvPolynomial (Fin (m + n)) ℤ,
        S.points = {x | F.holds (prependVector params n x)} ∧
          ∀ x, eval₂Hom (Int.castRingHom K) (prependVector params n x) W = eval x G := by
  obtain ⟨m, coeff, Q, hQ⟩ := exists_integer_coefficient_block (fun _ : Fin 1 => G)
  let p := S.parameterCount
  let params := prependVector S.parameters m coeff
  let old := originalIndex (p + m) n ∘ originalIndex p m
  let height := originalIndex (p + m) n ∘ prependedIndex p m
  let point := prependedIndex (p + m) n
  let F := S.formula.rename (prependVector old n point)
  let W := MvPolynomial.rename (prependVector height n point) (Q 0)
  have hold (x : Fin n → K) : prependVector params n x ∘ old = S.parameters := by
    funext i
    change prependVector params n x (originalIndex (p + m) n (originalIndex p m i)) =
      S.parameters i
    rw [prependVector_originalIndex]
    exact prependVector_originalIndex _ _ _ _
  have hheight (x : Fin n → K) : prependVector params n x ∘ height = coeff := by
    funext i
    change prependVector params n x (originalIndex (p + m) n (prependedIndex p m i)) = coeff i
    rw [prependVector_originalIndex]
    exact prependVector_prependedIndex _ _ _ _
  have hpoint (x : Fin n → K) : prependVector params n x ∘ point = x :=
    funext fun _ => prependVector_prependedIndex _ _ _ _
  have hF : S.points = {x | F.holds (prependVector params n x)} := by
    ext x
    change S.formula.holds (prependVector S.parameters n x) ↔ F.holds (prependVector params n x)
    rw [show F = S.formula.rename (prependVector old n point) from rfl,
      OrderedPolynomialFormula.rename_holds, ← prependVector_comp, hold, hpoint]
  have hW (x : Fin n → K) :
      eval₂Hom (Int.castRingHom K) (prependVector params n x) W = eval x G := by
    rw [show W = MvPolynomial.rename (prependVector height n point) (Q 0) from rfl,
      eval₂Hom_rename, ← prependVector_comp, hheight, hpoint, ← eval_specializeCoefficientBlock,
      hQ]
  exact ⟨p + m, params, F, W, hF, hW⟩

/-- A polynomial over the field attains a minimum on a nonempty
definable set of points that is closed and bounded. -/
theorem exists_min_polynomial_on_definable_set (hK : HasQuadraticFactors K)
    (f : ℝ →+* K) (hf : StrictMono f) (S : PolynomiallyDefinableSet K n)
    (G : MvPolynomial (Fin n) K) (hne : S.points.Nonempty)
    (hb : ∃ r > 0, ∀ x ∈ S.points, ∀ i, |x i| < r) (hc : boxClosure S.points ⊆ S.points) :
    ∃ x ∈ S.points, ∀ y ∈ S.points, eval x G ≤ eval y G := by
  obtain ⟨_, params, F, W, hF, hW⟩ := exists_joint_integer_parameter_formula S G
  obtain ⟨x, hx, hxmin⟩ := OrderedPolynomialFormula.exists_min_polynomial_over_realClosed
    hK f hf F W params S.points hF hne hb hc
  exact ⟨x, hx, fun y hy => by simpa only [hW] using hxmin y hy⟩

end RealAlgebraicSets
