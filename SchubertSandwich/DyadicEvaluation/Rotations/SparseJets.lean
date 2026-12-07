import SchubertSandwich.DyadicEvaluation.Products
import SchubertSandwich.RationalRotations.JetLinear

/-!
# Sparse coordinate directions in derivative arrays

Each global coordinate direction selects one local direction or zero. This reindexing preserves
componentwise bounds and errors and agrees with the linear chain rule for the source variables.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Reindex derivative directions, assigning zero to absent local directions. -/
def sparseJet {ι κ R : Type*} [Zero R] (lookup : ι → Option κ) (a : SecondJet κ R) :
    SecondJet ι R where
  value := a.value
  first i := match lookup i with | none => 0 | some k => a.first k
  second i j := match lookup i, lookup j with
    | some k, some l => a.second k l
    | _, _ => 0

/-- A zero-preserving coefficient map commutes with sparse derivative reindexing. -/
theorem sparseJet_map {ι κ R S : Type*} [Zero R] [Zero S]
    (f : R → S) (hf : f 0 = 0) (lookup : ι → Option κ) (a : SecondJet κ R) :
    (sparseJet lookup a).map f = sparseJet lookup (a.map f) := by
  apply SecondJet.ext
  · rfl
  · intro i
    cases hi : lookup i <;> simp only [sparseJet, SecondJet.map, hi, hf]
  · intro i j
    cases hi : lookup i <;> cases hj : lookup j <;>
      simp only [sparseJet, SecondJet.map, hi, hj, hf]

/-- Sparse coordinate reindexing preserves every uniform component norm bound. -/
theorem sparseJet_bound {ι κ R : Type*} [SeminormedAddCommGroup R]
    (lookup : ι → Option κ) {a : SecondJet κ R} {M : ℝ} (ha : JetBound a M) :
    JetBound (sparseJet lookup a) M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha.1
  refine ⟨ha.1, fun i => ?_, fun i j => ?_⟩
  · cases hi : lookup i with
    | none => simpa only [sparseJet, hi, norm_zero] using hM
    | some k => simpa only [sparseJet, hi] using ha.2.1 k
  · cases hi : lookup i <;> cases hj : lookup j <;>
      simp only [sparseJet, hi, hj, norm_zero]
    · exact hM
    · exact hM
    · exact hM
    · exact ha.2.2 _ _

/-- Sparse coordinate reindexing preserves a uniform approximation error. -/
theorem sparseJet_close {ι κ R : Type*} [SeminormedAddCommGroup R]
    (lookup : ι → Option κ) {a b : SecondJet κ R} {ε : ℝ} (hab : JetClose a b ε) :
    JetClose (sparseJet lookup a) (sparseJet lookup b) ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hab.1
  refine ⟨hab.1, fun i => ?_, fun i j => ?_⟩
  · cases hi : lookup i with
    | none => simpa only [sparseJet, hi, sub_self, norm_zero] using hε
    | some k => simpa only [sparseJet, hi] using hab.2.1 k
  · cases hi : lookup i <;> cases hj : lookup j <;>
      simp only [sparseJet, hi, hj, sub_self, norm_zero]
    · exact hε
    · exact hε
    · exact hε
    · exact hab.2.2 _ _

/-- A linear source map selecting local directions gives precisely the sparse derivative array. -/
theorem secondJet_sparse {ι κ E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (directions : κ → E) (sourceDirections : ι → G) (L : G →L[ℝ] E)
    (lookup : ι → Option κ)
    (hdir : ∀ i, L (sourceDirections i) = match lookup i with | none => 0 | some k => directions k)
    {f : E → F} (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (fderiv ℝ f)) (x : G) :
    secondJet sourceDirections (fun y => f (L y)) x =
      sparseJet lookup (secondJet directions f (L x)) := by
  rw [secondJet_comp_linear sourceDirections L hf hf₂ x]
  apply SecondJet.ext
  · rfl
  · intro i
    change fderiv ℝ f (L x) (L (sourceDirections i)) = _
    rw [hdir i]
    cases hi : lookup i <;> simp only [hi, sparseJet, secondJet, map_zero]
  · intro i j
    change fderiv ℝ (fun y => fderiv ℝ f y (L (sourceDirections i))) (L x)
      (L (sourceDirections j)) = _
    rw [hdir i, hdir j]
    cases hi : lookup i <;> cases hj : lookup j <;>
      simp only [hi, hj, sparseJet, secondJet, map_zero, fderiv_const_apply, zero_apply]

end DyadicEvaluation
