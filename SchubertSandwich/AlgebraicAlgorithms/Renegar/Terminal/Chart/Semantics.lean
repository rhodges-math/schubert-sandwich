import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Output.Semantics
import SchubertSandwich.AlgebraicAlgorithms.Algebra.ChartSampleTruth

/-! # Use the same chart construction for the final derivative sign cells -/

namespace PolynomialSystems

open Polynomial MvPolynomial

/-- The final chart takes the one-variable derivative tests in their output order. -/
noncomputable def BlockState.freeChartTests (state : BlockState []) (degree : ℕ) :
    Fin (state.tests * (degree + 1)) → MvPolynomial (Fin 1) ℝ :=
  fun i => (uniqueAlgEquiv ℝ (Fin 1)).symm
    ((state.freeProjectionDerivatives degree i).map (Int.castRingHom ℝ))

/-- The free chart test evaluates its integer derivative at the sole coordinate. -/
theorem BlockState.freeChartTests_eval (state : BlockState []) (degree : ℕ)
    (i : Fin (state.tests * (degree + 1))) (x : Fin 1 → ℝ) :
    aeval x (state.freeChartTests degree i) =
      (state.freeProjectionDerivatives degree i).eval₂ (Int.castRingHom ℝ) (x 0) := by
  change MvPolynomial.eval₂ (algebraMap ℝ ℝ) x (state.freeChartTests degree i) = _
  rw [BlockState.freeChartTests, eval₂_uniqueAlgEquiv_symm]
  change ((state.freeProjectionDerivatives degree i).map (Int.castRingHom ℝ)).eval (x 0) = _
  exact eval_map _ _

private theorem uniquePolynomial_totalDegree_le {R : Type*} [CommSemiring R] (p : Polynomial R) :
    ((uniqueAlgEquiv R (Fin 1)).symm p).totalDegree ≤ p.natDegree := by
  classical
  rw [totalDegree_eq]
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coeff_uniqueAlgEquiv_symm] at hc
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
  exact le_natDegree_of_ne_zero hc

/-- Each real free chart test has total degree within the source degree bound. -/
theorem BlockState.freeChartTests_degree (state : BlockState []) {degree : ℕ}
    (hDegree : ∀ i, (state.polynomial i).totalDegree ≤ degree) (i : Fin (state.tests *
      (degree + 1))) :
    (state.freeChartTests degree i).totalDegree ≤ degree :=
  (uniquePolynomial_totalDegree_le _).trans (natDegree_map_le.trans
    (indexedDerivativeTest_degree _ _ (fun j => (natDegree_freeCoordinatePolynomial_le _).trans
      (hDegree j)) i))

/-- Every realized derivative sign profile has a representative in the finite chart table. -/
theorem BlockState.exists_freeChartProfile (state : BlockState []) {degree d : ℕ}
    (hDegree : ∀ i, (state.polynomial i).totalDegree ≤ degree)
    (hd : 1 < d) (he : Even d) (hCap : degree ≤ d - 1) (x : ℝ) :
    ∃ y ∈ sampleBlockPoints (state.freeChartTests degree) d,
      indexedSignProfile (state.freeProjectionDerivatives degree) (y 0) =
        indexedSignProfile (state.freeProjectionDerivatives degree) x := by
  let p := state.freeChartTests degree
  let v : Fin 1 → ℝ := fun _ => x
  obtain ⟨y, hy, hComp⟩ := exists_sampleBlockPoint_in_signComponent p hd he
    (fun i => (state.freeChartTests_degree hDegree i).trans hCap) v
  have h := connectedComponentIn_subset _ _ hComp
  refine ⟨y, hy, funext fun i => ?_⟩
  have hi : SignType.sign (aeval y (p i)) = SignType.sign (aeval v (p i)) := h i
  simpa only [p, v, indexedSignProfile, BlockState.freeChartTests_eval] using hi

/-- Accepted rows from the last charts give exactly the free state's truth set. -/
theorem BlockState.freeChartOutput_holds (state : BlockState []) {degree d : ℕ}
    (hDegree : ∀ i, (state.polynomial i).totalDegree ≤ degree)
    (hd : 1 < d) (he : Even d) (hCap : degree ≤ d - 1)
    (rows : List (Fin (state.tests * (degree + 1)) → SignType))
    (hRows : ∀ r, r ∈ rows ↔ ∃ y ∈ sampleBlockPoints (state.freeChartTests degree) d,
      state.truth y ∧ indexedSignProfile (state.freeProjectionDerivatives degree) (y 0) = r) :
    ∀ x, (indexedSignDNF (state.freeProjectionDerivatives degree) rows).holds x ↔
      state.truth (fun _ => x) := by
  classical
  let p := fun i => freeCoordinatePolynomial (state.polynomial i)
  let points := (sampleBlockPoints (state.freeChartTests degree) d).toList.map fun y => y 0
  have hp : ∀ i, (p i).natDegree ≤ degree := fun i =>
    (natDegree_freeCoordinatePolynomial_le _).trans (hDegree i)
  have hPoint (y : Fin 1 → ℝ) : (fun _ : Fin 1 => y 0) = y := by
    funext i
    fin_cases i
    rfl
  apply indexedDerivativeOutput_holds p hp _ state.freeConstantOnSignComponents points
  · intro x
    obtain ⟨y, hy, hProfile⟩ := state.exists_freeChartProfile hDegree hd he hCap x
    exact ⟨y 0, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, hProfile⟩
  · intro r
    rw [hRows]
    constructor
    · rintro ⟨y, hy, hTrue, hProfile⟩
      exact ⟨y 0, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, (hPoint y).symm ▸ hTrue,
        hProfile⟩
    · rintro ⟨x, hx, hTrue, hProfile⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨y, Finset.mem_toList.mp hy, (hPoint y) ▸ hTrue, hProfile⟩

end PolynomialSystems
