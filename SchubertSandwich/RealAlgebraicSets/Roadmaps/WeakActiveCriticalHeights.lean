import SchubertSandwich.RealAlgebraicSets.Roadmaps.BasicCentralTrace
import SchubertSandwich.PolynomialSystems.Roadmaps.CriticalFiberFamilies

/-! # Finite critical heights for the weak-inequality deformation -/

namespace RealAlgebraicSets

open Set Matrix MvPolynomial PolynomialSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n I : ℕ}

/-- Put the distinguished height row before the selected active rows. -/
def criticalHeightRows {k : ℕ} (e : Fin k ↪ Fin I) : Fin (k + 1) ↪ Option (Fin I) where
  toFun := Fin.cons none (some ∘ e)
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun r => ?_) i
    · exact Fin.cases (fun _ => rfl) (fun _ h => by cases h) j
    · refine Fin.cases (fun h => by cases h) (fun s h => ?_) j
      exact congrArg Fin.succ (e.injective (Option.some.inj h))

/-- A feasible row system with a nontrivial relation between the
active gradients and the gradient of the height. -/
def powerCriticalPoints {k : ℕ} (P : Option (Fin I) → MvPolynomial (Fin n) K)
    (e : Fin k ↪ Fin I) : Set (Fin n → K) :=
  {x | (∀ i, eval x (P (some (e i))) = 0) ∧
    ∃ w : Fin (k + 1) → K, w ≠ 0 ∧ ∀ j,
      ∑ i, w i * eval x (pderiv j (P (criticalHeightRows e i))) = 0}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A matrix whose columns span the codomain realizes every target. -/
theorem exists_all_targets_of_span_column_top {m : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (h : Submodule.span K (range A.col) = ⊤) (b : Fin m → K) : ∃ v, A *ᵥ v = b := by
  have hsub : Submodule.span K (range A.col) ≤ LinearMap.range A.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]
  have htop : LinearMap.range A.mulVecLin = ⊤ := top_unique (h ▸ hsub)
  exact LinearMap.range_eq_top.mp htop b

omit [IsStrictOrderedRing K] in
private theorem bad_weak_point_mem_critical (Q : Fin I → MvPolynomial (Fin n) K)
    (G : MvPolynomial (Fin n) K) (x : Fin n → K)
    (hx : ¬BasicRegularPoint (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) K) Q G x) :
    ∃ k, ∃ e : Fin k ↪ Fin I, x ∈ powerCriticalPoints (fun i => i.elim G Q) e := by
  classical
  let T := {i : Fin I | eval x (Q i) = 0}
  let k := Fintype.card T
  let e₀ : Fin k ≃ T := (Fintype.equivFin T).symm
  let e : Fin k ↪ Fin I := e₀.toEmbedding.trans (Function.Embedding.subtype _)
  let P (i : Option (Fin I)) := i.elim G Q
  let A : Matrix (Fin (k + 1)) (Fin n) K :=
    Matrix.of fun i j => eval x (pderiv j (P (criticalHeightRows e i)))
  have hA : Submodule.span K (range A.col) ≠ ⊤ := by
    intro htop
    apply hx
    intro t _ b
    obtain ⟨v, hv⟩ := exists_all_targets_of_span_column_top A htop (Fin.cons t (b ∘ e))
    refine ⟨v, ?_, fun i => Fin.elim0 i, fun i hi => ?_⟩
    · exact congrFun hv 0
    · let j := e₀.symm ⟨i, hi⟩
      have hj : e j = i := congrArg Subtype.val (e₀.apply_symm_apply ⟨i, hi⟩)
      have h : (∑ l, eval x (pderiv l (Q (e j))) * v l) = b (e j) := congrFun hv j.succ
      simpa only [hj] using h
  exact ⟨k, e, (fun i => (e₀ i).property), exists_left_annihilator_of_span_ne_top A hA⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every critical point of a larger active family is already critical
for some subfamily of size at most the number of variables. -/
theorem powerCriticalPoints_subset_small_union {k : ℕ}
    (P : Option (Fin I) → MvPolynomial (Fin n) K) (e : Fin k ↪ Fin I) :
    powerCriticalPoints P e ⊆ ⋃ r : Fin (n + 1), ⋃ f : Fin r.val ↪ Fin I,
      powerCriticalPoints P f := by
  intro x hx
  by_cases h : k ≤ n
  · exact mem_iUnion.mpr ⟨⟨k, by omega⟩, mem_iUnion.mpr ⟨e, hx⟩⟩
  · let f := (Fin.castLEEmb (show n ≤ k by omega)).trans e
    refine mem_iUnion.mpr ⟨⟨n, by omega⟩, mem_iUnion.mpr ⟨f, ?_⟩⟩
    let A : Matrix (Fin (n + 1)) (Fin n) K :=
      Matrix.of fun i j => eval x (pderiv j (P (criticalHeightRows f i)))
    refine ⟨fun i => hx.1 _, (full_column_minors_zero_iff_left_kernel A).mp (fun cols => ?_)⟩
    have hni : ¬Function.Injective cols := by
      intro he
      have hs := Fintype.card_le_of_injective cols he
      simp only [Fintype.card_fin] at hs
      omega
    obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hni
    exact Matrix.det_zero_of_column_eq hij (fun l => by simp only [Matrix.submatrix_apply, he])

/-- Good-rank leading forms bound the union of all small active
critical systems. -/
theorem finite_small_powerCriticalPoints
    (P : Option (Fin I) → MvPolynomial (Fin n) K) (B : Matrix (Option (Fin I)) (Fin n) K)
    (hB : HasGoodRank B) {d : ℕ} (hd : 0 < d) (hdegree : ∀ i, (P i).totalDegree ≤ d)
    (hlead : ∀ i, homogeneousComponent d (P i) = weightedPowerPolynomial (B i) d) :
    let T := ⋃ r : Fin (n + 1), ⋃ e : Fin r.val ↪ Fin I, powerCriticalPoints P e
    T.Finite ∧ T.ncard ≤ ∑ r : Fin (n + 1), I ^ r.val * (d * (r.val + 1)) ^ n := by
  classical
  let C (r : Fin (n + 1)) (e : Fin r.val ↪ Fin I) := powerCriticalPoints P e
  let S (r : Fin (n + 1)) := ⋃ e, C r e
  let T := ⋃ r, S r
  have hC (r : Fin (n + 1)) (e : Fin r.val ↪ Fin I) :
      (C r e).Finite ∧ (C r e).ncard ≤ (d * (r.val + 1)) ^ n :=
    finite_criticalSet_of_goodLeadingPower (P ∘ criticalHeightRows e)
      (B.submatrix (criticalHeightRows e) id) (hB.submatrix (criticalHeightRows e)
        (Function.Embedding.refl _))
      hd (fun i => hdegree (criticalHeightRows e i)) (fun i => hlead (criticalHeightRows e i))
  have hT : T.Finite := Set.finite_iUnion (fun r => Set.finite_iUnion fun e => (hC r e).1)
  have hS (r : Fin (n + 1)) : (S r).ncard ≤ I ^ r.val * (d * (r.val + 1)) ^ n := by
    have he := Fintype.card_le_of_injective (fun e : Fin r.val ↪ Fin I => (e : Fin r.val → Fin I))
      Function.Embedding.coe_injective
    have hc : Fintype.card (Fin r.val ↪ Fin I) ≤ I ^ r.val := by simpa using he
    calc
      _ ≤ ∑ e, (C r e).ncard := Set.ncard_iUnion_le_of_fintype (C r)
      _ ≤ ∑ _e : Fin r.val ↪ Fin I, (d * (r.val + 1)) ^ n := Finset.sum_le_sum fun e _ => (hC r e).2
      _ = Fintype.card (Fin r.val ↪ Fin I) * (d * (r.val + 1)) ^ n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  exact ⟨hT, (Set.ncard_iUnion_le_of_fintype S).trans (Finset.sum_le_sum fun r _ => hS r)⟩

/-- A weak-inequality set with good-rank leading power forms has at
most the displayed number of exceptional height values. -/
theorem exists_finite_bad_weak_heights (Q : Fin I → MvPolynomial (Fin n) K)
    (G : MvPolynomial (Fin n) K) (B : Matrix (Option (Fin I)) (Fin n) K) (hB : HasGoodRank B)
    {d : ℕ} (hd : 0 < d) (hdegree : ∀ i : Option (Fin I), (i.elim G Q).totalDegree ≤ d)
    (hlead : ∀ i : Option (Fin I), homogeneousComponent d (i.elim G Q) = weightedPowerPolynomial
      (B i) d) :
    ∃ C : Set K, C.Finite ∧ C.ncard ≤ ∑ r : Fin (n + 1), I ^ r.val * (d * (r.val + 1)) ^ n ∧
      ∀ x : Fin n → K, ¬BasicRegularPoint (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) K) Q G x →
        eval x G ∈ C := by
  let P (i : Option (Fin I)) := i.elim G Q
  let T := ⋃ r : Fin (n + 1), ⋃ e : Fin r.val ↪ Fin I, powerCriticalPoints P e
  have hT := finite_small_powerCriticalPoints P B hB hd hdegree hlead
  refine ⟨(fun x => eval x G) '' T, hT.1.image _, (Set.ncard_image_le hT.1).trans hT.2, ?_⟩
  · intro x hx
    obtain ⟨k, e, he⟩ := bad_weak_point_mem_critical Q G x hx
    exact ⟨x, powerCriticalPoints_subset_small_union P e he, rfl⟩

end RealAlgebraicSets
