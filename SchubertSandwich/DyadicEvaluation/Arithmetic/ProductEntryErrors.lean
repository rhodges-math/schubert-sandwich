import SchubertSandwich.DyadicEvaluation.Arithmetic.FiniteRealBlocks
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetLoopWords
import SchubertSandwich.DyadicEvaluation.ProductPrecision

/-!
# Selected entry errors for rational and exact matrix products

The natural rational accumulator restricts to the finite derivative product in reverse stream
order. Canonical realification then compares it with the exact complex matrix jet product.
-/

namespace DyadicEvaluation

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- Guarded rational factor tables approximate each selected exact complex product component. -/
theorem natJetLoop_finite_component_error {n d : ℕ}
    (approx : ℕ → NatMatrixJet ℚ)
    (exact : ℕ → SecondJet (Fin d) (Matrix (Fin n) (Fin n) ℂ)) (a K : ℕ)
    (hclose : ∀ k < K, MatrixJetClose
      (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (approx k)))
      ((exact k).map complexRealFinMatrix) ((1 / 2 : ℝ) ^ productPrecision a (2 * n) K))
    (ha : ∀ k < K, MatrixJetBound
      (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (approx k))) 4160)
    (order : Fin 3) (u v : Fin d) (i j : Fin (2 * n)) :
    |((natJetEntry (2 * n) d (natMatrixJetLoop (2 * n) approx K)
        (finiteJetIndex (2 * n) d order u v i j) : ℚ) : ℝ) -
      jetComponent (matrixEntryJet
        ((jetProduct ((List.range K).reverse.map exact)).map complexRealFinMatrix) i j)
        order u v| ≤ (1 / 2 : ℝ) ^ (a + 1) := by
  have hprod := matrixJetProduct_close_binary_stream
    (fun k => matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (approx k)))
    (fun k => (exact k).map complexRealFinMatrix) a K hclose ha
  have hfinite : matrixJetOfNat (2 * n) d
      (natMatrixJetMap (Rat.castHom ℝ) (natMatrixJetLoop (2 * n) approx K)) =
      jetProduct ((List.range K).reverse.map fun k =>
        matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (approx k))) := by
    rw [natMatrixJetMap_loop, natMatrixJetLoop_reverse, matrixJetOfNat_product]
    simp only [List.map_map, Function.comp_def]
    rfl
  have hmap := complexRealFinJet_product ((List.range K).reverse.map exact)
  have hcmp : MatrixJetClose (matrixJetOfNat (2 * n) d
      (natMatrixJetMap (Rat.castHom ℝ) (natMatrixJetLoop (2 * n) approx K)))
      ((jetProduct ((List.range K).reverse.map exact)).map complexRealFinMatrix)
      ((1 / 2 : ℝ) ^ (a + 1)) := by
    rw [hfinite, hmap]
    simpa only [List.map_map, Function.comp_def] using hprod
  have hentry := natJetEntry_finite_component (2 * n) d
    (natMatrixJetMap (Rat.castHom ℝ) (natMatrixJetLoop (2 * n) approx K)) order u v i j
  rw [natJetEntry_map] at hentry
  change ((natJetEntry (2 * n) d (natMatrixJetLoop (2 * n) approx K)
    (finiteJetIndex (2 * n) d order u v i j) : ℚ) : ℝ) = _ at hentry
  rw [hentry]
  fin_cases order
  · exact (hcmp i j).1
  · exact (hcmp i j).2.1 u
  · exact (hcmp i j).2.2 u v

end DyadicEvaluation
