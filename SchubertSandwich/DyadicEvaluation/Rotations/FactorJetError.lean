import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopError
import SchubertSandwich.DyadicEvaluation.Rotations.FactorJetBounds
import SchubertSandwich.DyadicEvaluation.Arithmetic.ProductEntryErrors

/-!
# Certified concrete dyadic outputs against exact complex products

The factor bridges supply binary jet errors. Polynomial guard precision absorbs finite
matrix-product growth; the final rational signed truncation consumes the remaining half unit.
-/

namespace DyadicEvaluation

open RationalRotations Encodings
open scoped Matrix.Norms.Frobenius

/-- Concrete mixed product words approximate every exact value or derivative component. -/
theorem rotationProductWords_jet_error {n d : ℕ} (K a L : ℕ)
    (phase adjoint : ℕ → Bool) (active radial angular : ℕ → ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ) (pθ : ℕ → ℤ) (tθ : ℕ → ℕ)
    (exact : ℕ → SecondJet (Fin d) (Matrix (Fin n) (Fin n) ℂ))
    (hfits : ∀ k < K, |p k| ≤ (2 : ℤ) ^ L ∧ t k ≤ 2 ^ L ∧
      |pθ k| ≤ (2 : ℤ) ^ L ∧ tθ k ≤ 2 ^ L)
    (hpos : ∀ k < K, 0 < t k ∧ 0 < tθ k)
    (hθ : ∀ k < K, |(((pθ k : ℚ) / tθ k : ℚ) : ℝ)| ≤ 1)
    (hclose : ∀ k < K, MatrixJetClose
      (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
        (rotationFactorJet (phase k) (adjoint k) n (active k) (radial k) (angular k)
          ((p k : ℚ) / t k) ((pθ k : ℚ) / tθ k) (productPrecision a (2 * n) K))))
      ((exact k).map complexRealFinMatrix) ((1 / 2 : ℝ) ^ productPrecision a (2 * n) K))
    (order : Fin 3) (u v : Fin d) (i j : Fin (2 * n)) :
    |(rationalWordValue (rotationProductWidth a L n K)
      (rotationProductWords n d K (finiteJetIndex (2 * n) d order u v i j) a L
        phase adjoint active radial angular p t pθ tθ) : ℝ) -
      jetComponent (matrixEntryJet
        ((jetProduct ((List.range K).reverse.map exact)).map complexRealFinMatrix) i j)
        order u v| < (1 / 2 : ℝ) ^ a := by
  let approx := fun k => rotationFactorJet (phase k) (adjoint k) n
    (active k) (radial k) (angular k) ((p k : ℚ) / t k) ((pθ k : ℚ) / tθ k)
      (productPrecision a (2 * n) K)
  have ha : ∀ k < K, MatrixJetBound (matrixJetOfNat (2 * n) d
      (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (approx k))) 4160 := by
    intro k hk
    exact rotationFactorJet_bound (phase k) (adjoint k) n d (active k) (radial k) (angular k)
      ((p k : ℚ) / t k) ((pθ k : ℚ) / tθ k) (hθ k hk) (productPrecision a (2 * n) K)
  have hproduct := natJetLoop_finite_component_error approx exact a K hclose ha order u v i j
  have hround := rotationProductWords_rational_error n d K
    (finiteJetIndex (2 * n) d order u v i j) a L phase adjoint active radial angular p t pθ tθ
      hfits hpos (finiteJetIndex_lt (2 * n) d order u v i j)
  have hsum := add_lt_add_of_lt_of_le hround hproduct
  have htriangle := abs_sub_le
    (rationalWordValue (rotationProductWidth a L n K)
      (rotationProductWords n d K (finiteJetIndex (2 * n) d order u v i j) a L
        phase adjoint active radial angular p t pθ tθ) : ℝ)
    ((natJetEntry (2 * n) d (natMatrixJetLoop (2 * n) approx K)
      (finiteJetIndex (2 * n) d order u v i j) : ℚ) : ℝ)
    (jetComponent (matrixEntryJet
      ((jetProduct ((List.range K).reverse.map exact)).map complexRealFinMatrix) i j) order u v)
  have hbudget : (1 / 2 : ℝ) ^ (a + 1) + (1 / 2 : ℝ) ^ (a + 1) = (1 / 2 : ℝ) ^ a := by
    rw [pow_succ]
    ring
  rw [hbudget] at hsum
  exact htriangle.trans_lt hsum

private theorem range_map_eq_ofFn {α : Type*} {K : ℕ} (f : Fin K → α) (g : ℕ → α)
    (hg : ∀ k hk, g k = f ⟨k, hk⟩) : (List.range K).map g = List.ofFn f := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro k hk hk'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact hg k (by simpa only [List.length_map, List.length_range] using hk)

/-- A concrete product output approximates the jet of a smooth factor product. -/
theorem rotationProductWords_function_error {n d : ℕ} (K a L : ℕ)
    (phase adjoint : ℕ → Bool) (active radial angular : ℕ → ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ) (pθ : ℕ → ℤ) (tθ : ℕ → ℕ)
    (factors : Fin K → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (hf : ∀ k, ContDiff ℝ 2 (factors k)) (x : Fin d → ℝ)
    (hfits : ∀ k < K, |p k| ≤ (2 : ℤ) ^ L ∧ t k ≤ 2 ^ L ∧
      |pθ k| ≤ (2 : ℤ) ^ L ∧ tθ k ≤ 2 ^ L)
    (hpos : ∀ k < K, 0 < t k ∧ 0 < tθ k)
    (hθ : ∀ k < K, |(((pθ k : ℚ) / tθ k : ℚ) : ℝ)| ≤ 1)
    (hclose : ∀ k : Fin K, MatrixJetClose
      (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
        (rotationFactorJet (phase k.val) (adjoint k.val) n (active k.val) (radial k.val)
          (angular k.val) ((p k.val : ℚ) / t k.val) ((pθ k.val : ℚ) / tθ k.val)
          (productPrecision a (2 * n) K))))
      ((secondJet (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
        (factors k) x).map complexRealFinMatrix) ((1 / 2 : ℝ) ^ productPrecision a (2 * n) K))
    (order : Fin 3) (u v : Fin d) (i j : Fin (2 * n)) :
    |(rationalWordValue (rotationProductWidth a L n K)
      (rotationProductWords n d K (finiteJetIndex (2 * n) d order u v i j) a L
        phase adjoint active radial angular p t pθ tθ) : ℝ) -
      jetComponent (matrixEntryJet
        ((secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
          (fun y => (List.ofFn (fun k => factors k y)).reverse.prod) x).map
          complexRealFinMatrix) i j) order u v| < (1 / 2 : ℝ) ^ a := by
  let directions := fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)
  let exactJet := fun k : ℕ => if hk : k < K then secondJet directions (factors ⟨k, hk⟩) x
    else jetOne
  have hnatclose : ∀ k < K, MatrixJetClose
      (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
        (rotationFactorJet (phase k) (adjoint k) n (active k) (radial k) (angular k)
          ((p k : ℚ) / t k) ((pθ k : ℚ) / tθ k) (productPrecision a (2 * n) K))))
      ((exactJet k).map complexRealFinMatrix) ((1 / 2 : ℝ) ^ productPrecision a (2 * n) K) := by
    intro k hk
    simpa only [exactJet, dite_eq_left hk] using hclose ⟨k, hk⟩
  have herror := rotationProductWords_jet_error K a L phase adjoint active radial angular
    p t pθ tθ exactJet hfits hpos hθ hnatclose order u v i j
  have hjets : (List.range K).map exactJet =
      List.ofFn (fun k => secondJet directions (factors k) x) := by
    apply range_map_eq_ofFn
    intro k hk
    exact dite_eq_left hk
  let functions : List ((Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) :=
    (List.ofFn factors).reverse
  have hfunctions : ∀ f ∈ functions, ContDiff ℝ 2 f := by
    intro f hmem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hmem)
    exact hf k
  have hjet := secondJet_prod directions functions hfunctions x
  have hfun : (fun y => (functions.map (fun f => f y)).prod) =
      fun y => (List.ofFn (fun k => factors k y)).reverse.prod := by
    funext y
    simp only [functions, List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [hfun] at hjet
  rw [List.map_reverse, hjets] at herror
  rw [hjet]
  simpa only [functions, List.map_reverse, List.map_ofFn, Function.comp_def] using herror

end DyadicEvaluation
