import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoxTopology
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableExtrema
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmCoefficientParameters
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Extrema on polynomial level sets inside coordinate boxes -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- The level set inside a closed coordinate box. -/
def boundedPolynomialLevel (P : MvPolynomial (Fin n) K) (x : Fin n → K) (r : K) :
    Set (Fin n → K) :=
  {z | eval z P = 0 ∧ ∀ i, |z i - x i| ≤ r}

private def allSignAtomsAux {a : ℕ} (s : List (Fin a)) : SignFormula a :=
  s.foldr (fun i f => .conj (.atom i) f) (.truth true)

private theorem holds_allSignAtomsAux {a : ℕ} (s : List (Fin a)) (tests : Fin a → Prop) :
    (allSignAtomsAux s).holds tests ↔ ∀ i ∈ s, tests i := by
  induction s with
  | nil => simp [allSignAtomsAux, SignFormula.holds]
  | cons i l ih =>
    change tests i ∧ (allSignAtomsAux l).holds tests ↔ _
    rw [ih]
    simp

private theorem exists_definable_bounded_level (P : MvPolynomial (Fin n) K) (x : Fin n → K)
    (r : K) :
    ∃ T : PolynomiallyDefinableSet K n, T.points = boundedPolynomialLevel P x r := by
  let lower (i : Fin n) := X i - C (x i - r)
  let upper (i : Fin n) := C (x i + r) - X i
  let Q : Fin (n + n + 1) → MvPolynomial (Fin n) K := Fin.cons P (Fin.append lower upper)
  let tests : Fin (n + n + 1) → SignTest := Fin.cons .eq (fun _ => .ge)
  obtain ⟨T, hT⟩ := exists_parameterized_signFormula Q tests (allSignAtomsAux (List.finRange (n +
    n + 1)))
  refine ⟨T, ?_⟩
  ext z
  have h := hT K (RingHom.id K) z
  change z ∈ (T.mapParameters (RingHom.id K)).points ↔ _
  rw [h, holds_allSignAtomsAux]
  simp only [List.mem_finRange, forall_const]
  have hsplit : (∀ i, signTestInField (tests i) (eval₂ (RingHom.id K) z (Q i))) ↔
      eval z P = 0 ∧ (∀ i, 0 ≤ z i - (x i - r)) ∧ (∀ i, 0 ≤ x i + r - z i) := by
    have hr (i : Fin n) : Q (Fin.natAdd n i).succ = upper i := Fin.append_right lower upper i
    refine ⟨fun h => ⟨h 0, ?_, ?_⟩, fun h i => ?_⟩
    · intro i
      simpa [Q, tests, lower, signTestInField] using h (Fin.castAdd n i).succ
    · intro i
      have hv := h (Fin.natAdd n i).succ
      rw [hr] at hv
      simpa [tests, upper, signTestInField] using hv
    · refine Fin.cases h.1 (fun j => ?_) i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa [Q, tests, lower, signTestInField] using h.2.1 l
      · rw [hr]
        simpa [tests, upper, signTestInField] using h.2.2 l
  rw [hsplit]
  change _ ↔ eval z P = 0 ∧ ∀ i, |z i - x i| ≤ r
  constructor
  · rintro ⟨h, hl, hu⟩
    exact ⟨h, fun i => abs_le.mpr ⟨by linarith [hl i], by linarith [hu i]⟩⟩
  · rintro ⟨h, hb⟩
    exact ⟨h, fun i => by linarith [(abs_le.mp (hb i)).1], fun i => by linarith [(abs_le.mp
      (hb i)).2]⟩

private theorem isClosed_boundedPolynomialLevel [TopologicalSpace K] [OrderTopology K]
    [IsTopologicalRing K] (P : MvPolynomial (Fin n) K) (x : Fin n → K) (r : K) :
    IsClosed (boundedPolynomialLevel P x r) := by
  have hEq : boundedPolynomialLevel P x r = (fun z => eval z P) ⁻¹' {0} ∩
      ⋂ i : Fin n, (fun z : Fin n → K => z i - x i) ⁻¹' Icc (-r) r := by
    ext z
    simp [boundedPolynomialLevel, abs_le]
  rw [hEq]
  exact (isClosed_singleton.preimage (MvPolynomial.continuous_eval P)).inter
    (isClosed_iInter fun i => isClosed_Icc.preimage ((continuous_apply i).sub continuous_const))

end RealAlgebraicSets
