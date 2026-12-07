import SchubertSandwich.PolynomialSystems.Elimination.SamplingProjectionTests

/-! # Cardinality of the explicit projection-test address family -/

namespace PolynomialSystems

variable {m n d : ℕ}

/-- Product coordinates for a sampling shape. -/
abbrev SamplingShapeTuple (m n d : ℕ) :=
  (Fin (n + 1) → Option (LiftedSignTest (Fin m))) ×
    Fin (resultantMatrixBound (n + 1) (sampleEquationDegree n d) + 1) ×
    Fin (resultantMatrixBound (n + 1) (sampleEquationDegree n d) * (2 * (n + 2)) + 1) ×
    Fin (sampleFactorBound n d + 1) × Fin (n * sampleFactorBound n d ^ 2 + 1) × Fin
      (sampleFactorBound n d)

/-- A sample chart is equivalent to the product of its address fields. -/
def samplingShapeTupleEquiv : SamplingShape m n d ≃ SamplingShapeTuple m n d where
  toFun s := ⟨s.rows, s.outerOrder, s.innerOrder, s.liftOrder, s.direction, s.chartOrder⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv := by intro s; cases s; rfl
  right_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl

/-- The finite product of address fields makes the chart type finite. -/
instance instFintypeSamplingShape : Fintype (SamplingShape m n d) :=
  Fintype.ofEquiv _ samplingShapeTupleEquiv.symm

/-- The product cardinality of the six sampling addresses. -/
theorem card_samplingShape (m n d : ℕ) :
    let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
    let D := sampleFactorBound n d
    Fintype.card (SamplingShape m n d) =
      (6 * m + 3) ^ (n + 1) * ((N + 1) * ((N * (2 * (n + 2)) + 1) * ((D + 1) * ((n * D ^ 2 + 1) *
        D)))) := by
  have hr : Fintype.card (Option (LiftedSignTest (Fin m))) = 6 * m + 3 := by
    simp only [LiftedSignTest, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    omega
  rw [Fintype.card_congr samplingShapeTupleEquiv]
  simp only [SamplingShapeTuple, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hr]

/-- Tagged tuples for the coefficient and Gram tests. -/
abbrev SamplingProjectionAddressTuple (m n d : ℕ) :=
  Fin (sampleFactorBound n d + 1) ⊕
    (SamplingTestTarget m × Fin (sampleTestDegreeBound n d + 1)) ⊕
    (SamplingTestTarget m × Fin (sampleFactorBound n d + 1) × Fin (sampleTestDegreeBound n d + 1) ×
      Fin (sampleFactorBound n d + sampleTestDegreeBound n d + 1))

/-- The projected test address separates its three tagged field layouts. -/
def samplingProjectionAddressTupleEquiv : SamplingProjectionAddress m n d ≃
  SamplingProjectionAddressTuple m n d where
  toFun
    | .parameterCoeff i => .inl i
    | .testCoeff i j => .inr (.inl (i, j))
    | .gramCoeff i a b j => .inr (.inr (i, a, b, j))
  invFun
    | .inl i => .parameterCoeff i
    | .inr (.inl (i, j)) => .testCoeff i j
    | .inr (.inr (i, a, b, j)) => .gramCoeff i a b j
  left_inv := by intro a; cases a <;> rfl
  right_inv := by rintro (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩)) <;> rfl

/-- The bounded fields give a finite type of projection test addresses. -/
instance instFintypeSamplingProjectionAddress : Fintype (SamplingProjectionAddress m n d) :=
  Fintype.ofEquiv _ samplingProjectionAddressTupleEquiv.symm

/-- The number of addresses is the sum of the sizes of the three layouts. -/
theorem card_samplingProjectionAddress (m n d : ℕ) :
    let D := sampleFactorBound n d
    let B := sampleTestDegreeBound n d
    Fintype.card (SamplingProjectionAddress m n d) =
      (D + 1) + ((m + 2) * (B + 1) + (m + 2) * ((D + 1) * ((B + 1) * (D + B + 1)))) := by
  rw [Fintype.card_congr samplingProjectionAddressTupleEquiv]
  simp only [SamplingProjectionAddressTuple, SamplingTestTarget, Fintype.card_sum,
    Fintype.card_prod,
    Fintype.card_option, Fintype.card_fin, Nat.add_assoc]

end PolynomialSystems
