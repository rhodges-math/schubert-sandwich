import SchubertSandwich.RealAlgebraicSets.Elimination.QuantifiedSignComponents
import SchubertSandwich.PolynomialSystems.Renegar

/-! # The connected sign invariant for one quantifier block -/

namespace PolynomialSystems

open MvPolynomial Set

/-- Truth is constant on each connected component of each sign region of a family. -/
def ConstantOnSignComponents {X ι : Type*} [TopologicalSpace X] (p : ι → X → ℝ) (truth : X → Prop)
  : Prop :=
  ∀ x y, y ∈ connectedComponentIn {z | ∀ i, SignType.sign (p i z) = SignType.sign (p i x)} x →
    (truth x ↔ truth y)

variable {m n d b : ℕ}

/-- Eliminating one block sends the connected sign invariant to the projected
family of base tests. -/
theorem block_constantOnSignComponents
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (hd : 1 < d) (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d - 1)
    (q : RealQuantifier) (truth : (Fin b → ℝ) × (Fin n → ℝ) → Prop)
    (hTruth : ConstantOnSignComponents (fun i p => aeval p.2 (samplingSpecialize g p.1 i)) truth) :
    ConstantOnSignComponents
      (fun sa : SamplingShape m n d × SamplingProjectionAddress m n d => fun p : Fin b → ℝ =>
        samplingBaseEval p (samplingProjectionTest g sa.1 sa.2))
      (fun z => q.holds (fun x => truth (z, x))) := by
  intro u v hv
  let family := fun sa : SamplingShape m n d × SamplingProjectionAddress m n d =>
    fun p : Fin b → ℝ => samplingBaseEval p (samplingProjectionTest g sa.1 sa.2)
  let S := {z | ∀ i, SignType.sign (family i z) = SignType.sign (family i u)}
  let C := connectedComponentIn S u
  have ha : u ∈ C := mem_connectedComponentIn (fun i => rfl)
  let T := ↥C
  let _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  let base : T → Fin b → ℝ := Subtype.val
  have hBase : Continuous base := continuous_subtype_val
  have hProfile (s : SamplingShape m n d) (a : SamplingProjectionAddress m n d) (x y : T) :
      samplingBaseEval (base x) (samplingProjectionTest g s a) = 0 ↔
        samplingBaseEval (base y) (samplingProjectionTest g s a) = 0 := by
    have hx := (connectedComponentIn_subset S u x.property) (s, a)
    have hy := (connectedComponentIn_subset S u y.property) (s, a)
    change family (s, a) (base x) = 0 ↔ family (s, a) (base y) = 0
    have hSig : SignType.sign (family (s, a) (base x)) = SignType.sign (family (s, a) (base y)) :=
      hx.trans hy.symm
    calc
      _ ↔ SignType.sign (family (s, a) (base x)) = 0 := sign_eq_zero_iff.symm
      _ ↔ SignType.sign (family (s, a) (base y)) = 0 := by rw [hSig]
      _ ↔ _ := sign_eq_zero_iff
  let I : T × (Fin n → ℝ) → (Fin b → ℝ) × (Fin n → ℝ) := fun z => (base z.1, z.2)
  have hI : Continuous I := (hBase.comp continuous_fst).prodMk continuous_snd
  have hLocal (signs : Fin m → SignType) (p : T × (Fin n → ℝ))
      (hp : p ∈ samplingSignRegion g base signs)
      (z : T × (Fin n → ℝ)) (hz : z ∈ connectedComponentIn (samplingSignRegion g base signs) p) :
      truth (I p) ↔ truth (I z) := by
    have hSubset : I '' samplingSignRegion g base signs ⊆
        {z | ∀ i, SignType.sign (aeval z.2 (samplingSpecialize g z.1 i)) =
          SignType.sign (aeval (I p).2 (samplingSpecialize g (I p).1 i))} := by
      rintro _ ⟨w, hw, rfl⟩ i
      exact (hw i).trans (hp i).symm
    have hImg := hI.continuousOn.image_connectedComponentIn_subset hp (mem_image_of_mem _ hz)
    exact hTruth _ _ (connectedComponentIn_mono _ hSubset hImg)
  let u' : T := ⟨u, ha⟩
  let v' : T := ⟨v, hv⟩
  cases q with
  | exists' =>
    exact exists_truth_iff_of_projectionProfile g hd he hG base hBase hProfile (truth ∘ I) hLocal
      u' v'
  | forall' =>
    exact forall_truth_iff_of_projectionProfile g hd he hG base hBase hProfile (truth ∘ I) hLocal
      u' v'

end PolynomialSystems
