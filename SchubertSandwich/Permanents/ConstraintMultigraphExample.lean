import SchubertSandwich.Permanents.ConstraintMultigraphExamplePorts
import SchubertSandwich.Encodings.FixedFields

/-! # Exact orientation count for the two-variable disjunction

For each constrained port assignment, the cyclic links of distinct variables
contribute independently. The count uses the resulting six small sums and
splits the calculation by the two port choices at the first constraint.
-/

namespace Permanents

open scoped BigOperators

private def occurrences (v : Fin 6) : List (Fin 10) :=
  (![ [0], [3], [1, 4, 9], [2, 6], [5, 7], [8] ] : Fin 6 → List (Fin 10)) v

private theorem rank_count (v : Fin 6) :
    (occurrences v).length = max (fibreCount constraintMultigraphExampleSystem.var v) 1 := by
  fin_cases v <;> decide

private def pairAt (v : Fin 6) (i : Fin (occurrences v).length) :
    constraintMultigraphExampleSystem.VariablePair :=
  ⟨v, i.cast (rank_count v)⟩

private theorem pairAt_occurrence (v : Fin 6) (i : Fin (occurrences v).length) :
    constraintMultigraphExampleSystem.occurrencePairEquiv.symm (pairAt v i) =
      (occurrences v).get i := by
  apply constraintMultigraphExampleSystem.occurrencePairEquiv.injective
  rw [Equiv.apply_symm_apply, ClauseSystem.occurrencePairEquiv_apply]
  revert i
  fin_cases v <;> intro i <;> fin_cases i <;>
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_)) <;>
    simp only [pairAt, Fin.val_cast, ClauseSystem.occurrencePair_rank] <;> decide

private def previous {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by
    have := i.isLt
    split_ifs <;> omega⟩

private theorem previous_pairAt (v : Fin 6) (i : Fin (occurrences v).length) :
    constraintMultigraphExampleSystem.previousVariablePair (pairAt v i) =
      pairAt v (previous i) := by
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  change (if i.val = 0 then max (fibreCount constraintMultigraphExampleSystem.var v) 1 - 1
    else i.val - 1) = (if i.val = 0 then (occurrences v).length - 1 else i.val - 1)
  by_cases h : i.val = 0
  · rw [ite_eq_left h, ite_eq_left h]
    exact congrArg (fun n : ℕ => n - 1) (rank_count v).symm
  · rw [ite_eq_right h, ite_eq_right h]

private def cycleEquiv :
    (constraintMultigraphExampleSystem.VariablePair → Bool) ≃
      ∀ v : Fin 6, Fin (occurrences v).length → Bool where
  toFun cyc := fun v i => cyc (pairAt v i)
  invFun cyc := fun p => cyc p.1 (p.2.cast (rank_count p.1).symm)
  left_inv cyc := by
    funext p
    rcases p with ⟨v, i⟩
    rfl
  right_inv cyc := by
    funext v i
    rfl

private def localWeight (ports : Fin 10 × Bool → Bool) (v : Fin 6)
    (cyclic : Fin (occurrences v).length → Bool) (i : Fin (occurrences v).length) : ℕ :=
  let occurrence := (occurrences v).get i
  let forward := (!cyclic i).toNat + (!ports (occurrence, false)).toNat
  if forward + (cyclic (previous i)).toNat + (!ports (occurrence, true)).toNat = 2 then
    (Nat.choose 2 forward) ^ 2 else 0

private theorem localWeight_eq (ports : Fin 10 × Bool → Bool) (v : Fin 6)
    (cyclic : constraintMultigraphExampleSystem.VariablePair → Bool)
    (i : Fin (occurrences v).length) :
    constraintMultigraphExampleSystem.pairPortWeight 2 ports cyclic (pairAt v i) =
      localWeight ports v (cycleEquiv cyclic v) i := by
  rw [ClauseSystem.pairPortWeight_eq]
  dsimp only
  rw [pairAt_occurrence, previous_pairAt]
  rfl

private def choiceWeight (x : ConstraintMultigraphExampleChoice) : ℕ :=
  ∏ v : Fin 6,
    ∑ bits : Fin (2 ^ (occurrences v).length),
      ∏ i : Fin (occurrences v).length,
        localWeight (constraintMultigraphExamplePorts x) v
          ((Encodings.singleFieldBitEquiv (occurrences v).length).symm bits) i

private theorem weightedCycles_eq_choiceWeight (x : ConstraintMultigraphExampleChoice) :
    (∑ cyclic : constraintMultigraphExampleSystem.VariablePair → Bool, ∏ p,
      constraintMultigraphExampleSystem.pairPortWeight 2
        (constraintMultigraphExamplePorts x) cyclic p) = choiceWeight x := by
  classical
  let ports := constraintMultigraphExamplePorts x
  calc
    _ = ∑ a : ∀ v : Fin 6, Fin (occurrences v).length → Bool,
        ∏ v : Fin 6, ∏ i, localWeight ports v (a v) i := by
      apply Fintype.sum_equiv cycleEquiv
      intro cyclic
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro v _
      apply Fintype.prod_equiv (finCongr (rank_count v).symm)
      intro i
      exact localWeight_eq ports v cyclic (i.cast (rank_count v).symm)
    _ = ∏ v : Fin 6, ∑ a : Fin (occurrences v).length → Bool,
        ∏ i, localWeight ports v a i :=
      (Fintype.prod_sum (fun v a => ∏ i, localWeight ports v a i)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      apply Fintype.sum_equiv (Encodings.singleFieldBitEquiv (occurrences v).length)
      intro a
      simp only [Equiv.symm_apply_apply]
      rfl

private abbrev PortChoice := Fin 3 × Fin 3

private def ternaryChoicesEquiv : PortChoice × PortChoice × PortChoice ≃
    ConstraintMultigraphExampleChoice where
  toFun xyz := ![xyz.1, xyz.2.1, xyz.2.2]
  invFun xyz := (xyz 0, xyz 1, xyz 2)
  left_inv _ := rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

private def firstConstraintWeight (a : PortChoice) : ℕ :=
  ∑ b : PortChoice, ∑ c : PortChoice, choiceWeight ![a, b, c]

private def firstConstraintWeightTable : Fin 3 → Fin 3 → ℕ :=
  ![![9933750, 0, 0], ![0, 4027500, 2048000], ![0, 512000, 7925625]]

private theorem compute_firstConstraintWeight (i j : Fin 3) :
    firstConstraintWeight (i, j) = firstConstraintWeightTable i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem compute_allChoiceWeights :
    (∑ choices : ConstraintMultigraphExampleChoice, choiceWeight choices) = 24446875 := by
  calc
    _ = ∑ xyz : PortChoice × PortChoice × PortChoice, choiceWeight (ternaryChoicesEquiv xyz) :=
      (Equiv.sum_comp ternaryChoicesEquiv choiceWeight).symm
    _ = ∑ a : PortChoice, firstConstraintWeight a := by
      simp only [Fintype.sum_prod_type, firstConstraintWeight, ternaryChoicesEquiv]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [compute_firstConstraintWeight]
      decide

/-- The graph for the disjunction has exactly 24,446,875 labelled orientations. -/
theorem constraintMultigraph_example :
    Nat.card (constraintMultigraphExampleSystem.ExactOrientation 2) = 24446875 ∧
      Nat.card (constraintMultigraphExampleSystem.ExactOrientation 2) % 4 = 3 := by
  have h := constraintMultigraphExampleSystem.exactOrientationCount_eq_weighted_ports 2 (by decide)
  classical
  have he : Nat.card (constraintMultigraphExampleSystem.ExactOrientation 2) = 24446875 := by
    have hsub : (Finset.univ : Finset (Fin 10 × Bool → Bool)).subtype
        constraintMultigraphExampleSystem.ConstraintPortTargets = Finset.univ := by
      ext p
      simp
    rw [h, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, hsub]
    calc
      _ = ∑ x : ConstraintMultigraphExampleChoice, ∑ cyclic,
          ∏ p, constraintMultigraphExampleSystem.pairPortWeight 2
            (constraintMultigraphExamplePorts x) cyclic p := by
        symm
        apply Fintype.sum_equiv constraintMultigraphExamplePortEquiv
        intro x
        rfl
      _ = _ := by
        simp_rw [weightedCycles_eq_choiceWeight]
        exact compute_allChoiceWeights
  exact ⟨he, by simp only [he]⟩

end Permanents
