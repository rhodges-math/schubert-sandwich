import SchubertSandwich.CompactIncidence.IncidenceSpace
import SchubertSandwich.CompactIncidence.UnitaryIncidence
import SchubertSandwich.CompactIncidence.UnitaryChartRange
import SchubertSandwich.CompactIncidence.BranchSeparation

/-! # Evaluation on the polar space and its real lift

The evaluation map has the incidence projection as its unitary target
map. Its Hermitian coordinate map and squared distance coincide with the
corresponding lifted formulas on every representative in the closed cube.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation Set
open scoped Matrix.Norms.Frobenius ComplexOrder

/-- The real coordinates of the normalized lift, in dimension `2n²`. -/
def schubertPolarLift {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (ω : PolarParameterSpace (schubertWords u v w)) : Fin (2 * (n * n)) → ℝ :=
  (schubertSourceReindex u v w hb).symm (normalizedPolarLift _ ω)

/-- The lifted polar point lies in the closed parameter cube. -/
theorem schubertPolarLift_mem_Icc {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (ω : PolarParameterSpace (schubertWords u v w)) :
    schubertPolarLift u v w hb ω ∈ Icc 0 1 := by
  apply (coordinateReindex_mem_Icc (finCongr (schubertWords_dimension u v w hb)) _).mp
  change schubertSourceReindex u v w hb (schubertPolarLift u v w hb ω) ∈ Icc 0 1
  rw [schubertPolarLift, LinearIsometryEquiv.apply_symm_apply]
  exact normalizedPolarLift_mem_Icc _ ω

/-- The polar point represented by a lifted closed-cube point. -/
def wrapSchubertSource {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (x : Fin (2 * (n * n)) → ℝ) (hx : x ∈ Icc 0 1) :
    PolarParameterSpace (schubertWords u v w) :=
  wrapPolarSource (schubertWords u v w) (schubertSourceReindex u v w hb x)
    ((coordinateReindex_mem_Icc (finCongr (schubertWords_dimension u v w hb)) x).mpr hx)

/-- Every point of the polar space has a lifted representative in the closed unit cube. -/
@[simp] theorem wrapSchubertSource_schubertPolarLift {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (ω : PolarParameterSpace (schubertWords u v w)) :
    wrapSchubertSource u v w hb (schubertPolarLift u v w hb ω)
        (schubertPolarLift_mem_Icc u v w hb ω) = ω := by
  let e := schubertSourceReindex u v w hb
  let x : Icc (0 : Fin (schubertWords u v w).dimension → ℝ) 1 :=
    ⟨e (schubertPolarLift u v w hb ω),
      (coordinateReindex_mem_Icc (finCongr (schubertWords_dimension u v w hb)) _).mpr
        (schubertPolarLift_mem_Icc u v w hb ω)⟩
  let y : Icc (0 : Fin (schubertWords u v w).dimension → ℝ) 1 :=
    ⟨normalizedPolarLift _ ω, normalizedPolarLift_mem_Icc _ ω⟩
  have hxy : x = y := Subtype.ext (e.apply_symm_apply _)
  have h := congrArg (fun z : Icc (0 : Fin (schubertWords u v w).dimension → ℝ) 1 =>
    wrapPolarSource _ z.val z.property) hxy
  exact h.trans (wrapPolarSource_normalizedPolarLift _ ω)

/-- A lift with every coordinate below one is already its normalized representative. -/
theorem schubertPolarLift_wrap_of_mem_Ico {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (x : Fin (2 * (n * n)) → ℝ) (hx : x ∈ Icc 0 1) (hc : ∀ k, x k ∈ Ico 0 1) :
    schubertPolarLift u v w hb (wrapSchubertSource u v w hb x hx) = x := by
  apply (schubertSourceReindex u v w hb).injective
  rw [schubertPolarLift, LinearIsometryEquiv.apply_symm_apply]
  exact normalizedPolarLift_wrap_of_mem_Ico _ _ _
    (fun k => hc (finCongr (schubertWords_dimension u v w hb) k))

/-- Unitary evaluation on a wrapped point agrees with the lifted unitary evaluation. -/
@[simp] theorem evSchub_wrap {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (x : Fin (2 * (n * n)) → ℝ) (hx : x ∈ Icc 0 1) :
    evSchub u v w (wrapSchubertSource u v w hb x hx) = schubertUnitaryIncidence u v w hb x := by
  let z := schubertSourceReindex u v w hb x
  have hz : z ∈ Icc 0 1 :=
    (coordinateReindex_mem_Icc (finCongr (schubertWords_dimension u v w hb)) x).mpr hx
  calc
    _ = incidenceTarget (incidencePar u v w (wrapPolarSource _ z hz)) := rfl
    _ = incidenceTarget (liftedIncidencePar u v w z) :=
      congrArg (incidenceTarget (u := u) (v := v) (w := w)) (incidencePar_wrap u v w z hz)
    _ = _ := rfl

/-- The imaginary-Hermitian coordinate map of Schubert evaluation. -/
def evIm {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    PolarParameterSpace (schubertWords u v w) → Fin (2 * (n * n)) → ℝ :=
  targetCoords ∘ unitaryPairMatrices ∘ evSchub u v w

/-- The squared product Frobenius distance of the unitary pair from the identity. -/
def distISq {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ω : PolarParameterSpace (schubertWords u v w)) : ℝ :=
  squaredIdentityDistance (evSchub u v w ω).1.val +
    squaredIdentityDistance (evSchub u v w ω).2.val

/-- Hermitian coordinates agree with the lifted formula. -/
@[simp] theorem evIm_wrap {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (x : Fin (2 * (n * n)) → ℝ) (hx : x ∈ Icc 0 1) :
    evIm u v w (wrapSchubertSource u v w hb x hx) = schubertCoords u v w hb x := by
  simp only [evIm, Function.comp_apply, evSchub_wrap]
  rfl

/-- The squared distance on the polar space agrees with its lifted formula. -/
@[simp] theorem distISq_wrap {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v)
    (x : Fin (2 * (n * n)) → ℝ) (hx : x ∈ Icc 0 1) :
    distISq u v w (wrapSchubertSource u v w hb x hx) = schubertBranchMarker u v w hb x := by
  simp only [distISq, evSchub_wrap]
  rfl

/-- Near the target box, the distance distinguishes the two positive real parts from
every other choice of eigenvalue signs. -/
theorem evIm_branch_alternatives {n : ℕ} (hn : 0 < n) (u v w : Equiv.Perm (Fin n))
    (ω : PolarParameterSpace (schubertWords u v w))
    (hnear : Metric.infDist (WithLp.toLp 2 (evIm u v w ω))
      (WithLp.toLp 2 '' targetBox n) ≤ 1 / 100) :
    let G := evSchub u v w ω
    ((realHermitian G.1.val).PosDef ∧ (realHermitian G.2.val).PosDef → distISq u v w ω < 1 / 200) ∧
      (¬((realHermitian G.1.val).PosDef ∧ (realHermitian G.2.val).PosDef) →
        39 / 10 < distISq u v w ω) := by
  let G := evSchub u v w ω
  have hsmall := targetBox_near_imaginary_small hn hnear
  exact ⟨unitary_pair_positive_distance G.1.prop G.2.prop hsmall,
    unitary_pair_wrong_distance G.1.prop G.2.prop hsmall⟩

end CompactIncidence
