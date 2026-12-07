import SchubertSandwich.Paper.RealRotationEvaluation

/-!
# Typed locations of exact mixed rotation factors

These internal locations certify matrix and source indices. They are constructed from the
computed metadata, and are not additional input to the polynomial-time algorithm.
-/

noncomputable section

namespace Sandwich

open CompactIncidence RationalRotations DyadicEvaluation
open scoped Matrix.Norms.Frobenius

/-- A selected polar block or independent diagonal phase with valid source coordinates. -/
inductive RotationLocation (n d : ℕ) where
  | polar (active : Fin (n - 1)) (radial angular : Fin d) (hne : radial ≠ angular)
  | phase (active : Fin n) (angular : Fin d)

namespace RotationLocation

/-- Construct a typed location from the algorithm's natural metadata and its proved bounds. -/
def ofMetadata (n d : ℕ) (phase : Bool) (active radial angular : ℕ)
    (hphase : phase = true → active < n) (hpolar : phase = false → active < n - 1)
    (hangular : angular < d) (hradial : phase = false → radial < d)
    (hne : phase = false → radial ≠ angular) : RotationLocation n d :=
  if hp : phase = true then .phase ⟨active, hphase hp⟩ ⟨angular, hangular⟩
  else
    let hp' := Bool.eq_false_iff.mpr hp
    .polar ⟨active, hpolar hp'⟩ ⟨radial, hradial hp'⟩ ⟨angular, hangular⟩
      (Fin.ne_of_val_ne (hne hp'))

/-- Whether this location describes a diagonal phase. -/
def isPhase {n d : ℕ} : RotationLocation n d → Bool
  | .polar .. => false
  | .phase .. => true

/-- The natural matrix-block or diagonal coordinate used by the evaluator. -/
def active {n d : ℕ} : RotationLocation n d → ℕ
  | .polar i .. => i.val
  | .phase i .. => i.val

/-- The natural radius coordinate, or zero for a phase whose radius is unused. -/
def radial {n d : ℕ} : RotationLocation n d → ℕ
  | .polar _ r .. => r.val
  | .phase .. => 0

/-- The natural angular source coordinate used by the evaluator. -/
def angular {n d : ℕ} : RotationLocation n d → ℕ
  | .polar _ _ θ _ => θ.val
  | .phase _ θ => θ.val

/-- Typed locations are determined by their kind and natural metadata. -/
theorem ext {n d : ℕ} (a b : RotationLocation n d) (hp : a.isPhase = b.isPhase)
    (ha : a.active = b.active) (hr : a.radial = b.radial) (hθ : a.angular = b.angular) :
    a = b := by
  cases a with
  | polar i r θ hne =>
    cases b with
    | polar j s φ hne' =>
      have hi : i = j := Fin.ext ha
      have hr' : r = s := Fin.ext hr
      have hθ' : θ = φ := Fin.ext hθ
      subst j
      subst s
      subst φ
      rfl
    | phase j φ => contradiction
  | phase i θ =>
    cases b with
    | polar j s φ hne => contradiction
    | phase j φ =>
      have hi : i = j := Fin.ext ha
      have hθ' : θ = φ := Fin.ext hθ
      subst j
      subst φ
      rfl

/-- Constructing a typed location preserves its kind. -/
theorem ofMetadata_isPhase (n d : ℕ) (phase : Bool) (active radial angular : ℕ)
    (hphase hpolar hangular hradial hne) :
    (ofMetadata n d phase active radial angular hphase hpolar hangular hradial hne).isPhase =
      phase := by
  unfold ofMetadata
  split_ifs with hp
  · exact hp.symm
  · exact (Bool.eq_false_iff.mpr hp).symm

/-- Constructing a typed location preserves its matrix index. -/
theorem ofMetadata_active (n d : ℕ) (phase : Bool) (active radial angular : ℕ)
    (hphase hpolar hangular hradial hne) :
    (ofMetadata n d phase active radial angular hphase hpolar hangular hradial hne).active =
      active := by
  unfold ofMetadata
  split_ifs <;> rfl

/-- Constructing a typed location preserves its angular source index. -/
theorem ofMetadata_angular (n d : ℕ) (phase : Bool) (active radial angular : ℕ)
    (hphase hpolar hangular hradial hne) :
    (ofMetadata n d phase active radial angular hphase hpolar hangular hradial hne).angular =
      angular := by
  unfold ofMetadata
  split_ifs <;> rfl

/-- A typed location discards the unused phase radius and preserves a polar radius. -/
theorem ofMetadata_radial (n d : ℕ) (phase : Bool) (active radial angular : ℕ)
    (hphase hpolar hangular hradial hne) :
    (ofMetadata n d phase active radial angular hphase hpolar hangular hradial hne).radial =
      if phase then 0 else radial := by
  unfold ofMetadata
  split_ifs with hp
  · rfl
  · rfl

/-- The exact complex matrix selected by a location, with the requested adjoint. -/
def matrix {n d : ℕ} (loc : RotationLocation n d) (adjoint : Bool) (y : Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let base := match loc with
    | .polar i r θ _ => blockEmbed (adjacentEmbedding i) (polarRotation (y r) (y θ))
    | .phase i θ => phaseDiagonal (Pi.single i (y θ))
  if adjoint then star base else base

/-- The adjointed location is exactly the adjoint of its ordinary matrix value. -/
theorem matrix_true_eq_star {n d : ℕ} (loc : RotationLocation n d) (y : Fin d → ℝ) :
    loc.matrix true y = star (loc.matrix false y) := rfl

/-- A phase location evaluates the independent terminal phase factor. -/
theorem matrix_phase_false {n d : ℕ} (i : Fin n) (θ : Fin d) (y : Fin d → ℝ) :
    (RotationLocation.phase i θ).matrix false y = phaseDiagonal (Pi.single i (y θ)) := rfl

/-- Every typed mixed factor is smooth in the source coordinates. -/
theorem contDiff_matrix {n d : ℕ} (loc : RotationLocation n d) (adjoint : Bool) :
    ContDiff ℝ 2 (loc.matrix adjoint) := by
  cases loc with
  | polar i r θ hne =>
    have hf := (contDiff_blockEmbed (adjacentEmbedding i) 2).comp
      ((contDiff_polarMap 2).comp (coordinatePairCLM r θ).contDiff)
    cases adjoint
    · exact hf
    · exact contDiff_matrix_star hf
  | phase i θ =>
    have hs : ContDiff ℝ 2 (fun y : Fin d → ℝ => (Pi.single i (y θ) : Fin n → ℝ)) :=
      (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) 2 i).comp
        (contDiff_apply ℝ ℝ θ)
    have hf := (contDiff_phaseDiagonal 2).comp hs
    cases adjoint
    · exact hf
    · exact contDiff_matrix_star hf

/-- The concrete mixed-factor algorithm approximates the realified exact factor jet. -/
theorem error {n d : ℕ} (loc : RotationLocation n d) (adjoint : Bool)
    (x : ℕ → ℚ) (hθ : |(x loc.angular : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetClose (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (rotationFactorJet loc.isPhase adjoint n loc.active loc.radial loc.angular
        (x loc.radial) (x loc.angular) a)))
      ((secondJet (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
        (loc.matrix adjoint) (fun i => (x i.val : ℝ))).map complexRealFinMatrix)
      ((1 / 2 : ℝ) ^ a) := by
  have hf := loc.contDiff_matrix adjoint
  rw [← secondJet_complexRealFinMatrix _ (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))]
  cases loc with
  | polar i r θ hne =>
    exact rotationFactorJet_polar_source_error adjoint i r θ hne (fun j => x j.val) hθ a
  | phase i θ =>
    exact rotationFactorJet_phase_source_error adjoint i θ 0 (x 0) (fun j => x j.val) hθ a

end RotationLocation

end Sandwich
