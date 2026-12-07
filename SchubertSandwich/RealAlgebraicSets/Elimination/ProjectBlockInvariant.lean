import SchubertSandwich.PolynomialSystems.Elimination.SplitBlockPolynomial
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockSignInvariant
import SchubertSandwich.PolynomialSystems.Elimination.SamplingOrdinals

/-! # Projection of a quantifier block in the original coordinate order -/

namespace PolynomialSystems

open MvPolynomial Set

variable {m n b w d : ℕ}

/-- The new family contains just the coefficients and rank tests of the split
sample polynomials, in one fixed ordinal encoding. -/
noncomputable def projectedBlockFamily (e : Fin w ≃ Fin n ⊕ Fin b)
    (g : Fin m → MvPolynomial (Fin w) ℤ) (d : ℕ) :
    Fin (samplingProjectionOrdinal m n d).size → MvPolynomial (Fin b) ℤ :=
  fun i =>
    let a := (samplingProjectionOrdinal m n d).index.symm i
    samplingProjectionTest (fun j => splitBlockPolynomial e (g j)) a.1 a.2

/-- An innermost block may be eliminated as soon as the truth value is
constant on the connected components of the original sign conditions. -/
theorem projectBlock_constantOnSignComponents (e : Fin w ≃ Fin n ⊕ Fin b)
    (g : Fin m → MvPolynomial (Fin w) ℤ) (hd : 1 < d) (he : Even d)
    (hG : ∀ j, (g j).totalDegree ≤ d - 1) (q : RealQuantifier) (truth : (Fin w → ℝ) → Prop)
    (hTruth : ConstantOnSignComponents (fun j x => eval₂ (Int.castRingHom ℝ) x (g j)) truth) :
    ConstantOnSignComponents
      (fun j x => eval₂ (Int.castRingHom ℝ) x (projectedBlockFamily e g d j))
      (fun x => q.holds fun y => truth (Sum.elim y x ∘ e)) := by
  let G := fun j => splitBlockPolynomial e (g j)
  let mapPoint : (Fin b → ℝ) × (Fin n → ℝ) → (Fin w → ℝ) := fun p => Sum.elim p.2 p.1 ∘ e
  have hMapPoint : Continuous mapPoint := continuous_pi fun i => by
    change Continuous (fun p : (Fin b → ℝ) × (Fin n → ℝ) => Sum.elim p.2 p.1 (e i))
    rcases e i with i | i
    · exact (continuous_apply i).comp continuous_snd
    · exact (continuous_apply i).comp continuous_fst
  have heq (i : Fin m) (p : (Fin b → ℝ) × (Fin n → ℝ)) :
      aeval p.2 (samplingSpecialize G p.1 i) = eval₂ (Int.castRingHom ℝ) (mapPoint p) (g i) :=
    aeval_splitBlockPolynomial e (g i) p.1 p.2
  have hTruth' : ConstantOnSignComponents (fun i p => aeval p.2 (samplingSpecialize G p.1 i))
      (truth ∘ mapPoint) := by
    intro p r hr
    let S := {z : (Fin b → ℝ) × (Fin n → ℝ) | ∀ i, SignType.sign (aeval z.2 (samplingSpecialize G
      z.1 i)) =
      SignType.sign (aeval p.2 (samplingSpecialize G p.1 i))}
    have hImage := hMapPoint.continuousOn.image_connectedComponentIn_subset (s := S)
      (a := p) (fun _ => rfl) (mem_image_of_mem mapPoint hr)
    have hs : mapPoint '' S ⊆ {x | ∀ i, SignType.sign (eval₂ (Int.castRingHom ℝ) x (g i)) =
        SignType.sign (eval₂ (Int.castRingHom ℝ) (mapPoint p) (g i))} := by
      rintro _ ⟨z, hz, rfl⟩ j
      rw [← heq, ← heq]
      exact hz j
    exact hTruth _ _ (connectedComponentIn_mono _ hs hImage)
  have hProj := block_constantOnSignComponents G hd he
    (fun i => (splitBlockPolynomial_totalDegree_le e _).trans (hG i)) q (truth ∘ mapPoint) hTruth'
  intro x y hy
  let E := (samplingProjectionOrdinal m n d).index
  have hEq (u : Fin b → ℝ) :
      ({v | ∀ i, SignType.sign (eval₂ (Int.castRingHom ℝ) v (projectedBlockFamily e g d i)) =
        SignType.sign (eval₂ (Int.castRingHom ℝ) u (projectedBlockFamily e g d i))} : Set (Fin b →
          ℝ)) =
      {v | ∀ a : SamplingShape m n d × SamplingProjectionAddress m n d,
        SignType.sign (samplingBaseEval v (samplingProjectionTest G a.1 a.2)) =
          SignType.sign (samplingBaseEval u (samplingProjectionTest G a.1 a.2))} := by
    ext v
    constructor
    · intro h a
      change SignType.sign (eval₂ (Int.castRingHom ℝ) v (samplingProjectionTest G a.1 a.2)) =
        SignType.sign (eval₂ (Int.castRingHom ℝ) u (samplingProjectionTest G a.1 a.2))
      simpa only [projectedBlockFamily, E, Equiv.symm_apply_apply, G] using h (E a)
    · intro h i
      exact h (E.symm i)
  exact hProj x y (by rwa [← hEq])

end PolynomialSystems
