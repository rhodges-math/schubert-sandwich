import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.ShapeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Capacity

/-! # Common polynomial bounds over all padded joint degree arms -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Clamp unused address codes before computing any circuit shape. -/
def NeffJointProjectionDegrees.clamp (d : NeffJointProjectionDegrees) (cap : ℕ) :
    NeffJointProjectionDegrees :=
  ⟨min d.realDegree cap, min d.realFactorDegree cap, min d.imagDegree cap,
    min d.imagFactorDegree cap⟩

/-- Clamping leaves all genuine, in-cap degrees intact. -/
theorem NeffJointProjectionDegrees.clamp_eq {d : NeffJointProjectionDegrees} {cap : ℕ}
    (h : d.Bounded cap) : d.clamp cap = d := by
  obtain ⟨hr, hrf, hi, hif⟩ := h
  cases d
  simp only [NeffJointProjectionDegrees.clamp, min_eq_left hr, min_eq_left hrf, min_eq_left hi,
    min_eq_left hif]

/-- Unused padded codes can be clamped on their compact degree addresses. -/
theorem neffDegrees_clamp_directory {d : List Bool → NeffJointProjectionDegrees}
    (h : NeffJointProjectionDegreeDirectory d) {cap : List Bool → ℕ} (hCap : DirectoryNat cap) :
    NeffJointProjectionDegreeDirectory (fun x => (d x).clamp (cap x)) :=
  ⟨h.realDegree.min hCap, h.realFactorDegree.min hCap, h.imagDegree.min hCap,
    h.imagFactorDegree.min hCap⟩

/-- A genuine coordinate resultant and its normalized factor fit the layer-degree square. -/
theorem NeffJointProjectionDegrees.bounded_of_matches {d : NeffJointProjectionDegrees}
    {p : Polynomial ℤ} (hp : p ≠ 0) (hDegree : 0 < p.natDegree) (h : d.Matches p) :
    d.Bounded (p.natDegree * p.natDegree) := by
  have hRaw (coord : RootCoordinate) :
      (neffCoordinateProjection p coord).natDegree ≤ p.natDegree * p.natDegree :=
    rootCoordinateResultant_natDegree_le p p.natDegree coord
  have hFactor (coord : RootCoordinate) :
      (neffProjectionFactor (neffCoordinateProjection p coord)).natDegree ≤
        p.natDegree * p.natDegree := by
    let R := neffCoordinateProjection p coord
    have hR : R ≠ 0 := rootCoordinateResultant_ne_zero p p.natDegree hDegree le_rfl
      (Polynomial.leadingCoeff_ne_zero.mpr hp) coord
    have hMap : R.map (Int.castRingHom ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hR
    have hDiv : neffProjectionFactor R ∣ R.map (Int.castRingHom ℚ) :=
      (monicDetSquarefree_monic_dvd hMap).2
    exact ((Polynomial.natDegree_le_of_dvd hDiv hMap).trans
      Polynomial.natDegree_map_le).trans (hRaw coord)
  obtain ⟨hr, hrf, hi, hif⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr]
    exact hRaw .real
  · rw [hrf]
    exact hFactor .real
  · rw [hi]
    exact hRaw .imag
  · rw [hif]
    exact hFactor .imag

private theorem height_mono {degree degreeCap width widthCap : ℕ}
    (hd : degree ≤ degreeCap) (hw : width ≤ widthCap) :
    integerMonicFactorCoefficientBits degree width ≤
      integerMonicFactorCoefficientBits degreeCap widthCap := by
  unfold integerMonicFactorCoefficientBits
  gcongr

private theorem separation_mono {degree degreeCap width widthCap : ℕ}
    (hd : degree ≤ degreeCap) (hw : width ≤ widthCap) :
    integerRootSeparationBits degree width ≤ integerRootSeparationBits degreeCap widthCap := by
  unfold integerRootSeparationBits
  gcongr

/-- At the common degree cap there is only one separation polynomial to evaluate. -/
theorem neffJointProjectionSeparationBits_atCap (layer width cap : ℕ) :
    neffJointProjectionSeparationBits layer width (.atCap cap) =
      integerRootSeparationBits cap (integerMonicFactorCoefficientBits cap
        (neffCoordinateWidth layer width)) := by
  simp only [neffJointProjectionSeparationBits, NeffJointProjectionDegrees.atCap,
    neffProjectionArmSeparationBits, max_self]

/-- The largest layer and projected degrees bound all guard and threshold calculations. -/
theorem neffJointProjectionParameters_le {layer layerCap projectionCap : ℕ}
    (hLayer : layer ≤ layerCap) (width precision : ℕ) (d : NeffJointProjectionDegrees)
    (hd : d.Bounded projectionCap) :
    neffCoordinateWidth layer width ≤ neffCoordinateWidth layerCap width ∧
      neffJointProjectionSeparationBits layer width d ≤
        neffJointProjectionSeparationBits layerCap width (.atCap projectionCap) ∧
      neffJointProjectionGuard layer width precision d ≤
        neffJointProjectionGuard layerCap width precision (.atCap projectionCap) ∧
      neffJointProjectionThresholdBits layer width d ≤
        neffJointProjectionThresholdBits layerCap width (.atCap projectionCap) := by
  have hW : neffCoordinateWidth layer width ≤ neffCoordinateWidth layerCap width := by
    unfold neffCoordinateWidth
    gcongr
  obtain ⟨hr, hrf, hi, hif⟩ := hd
  have hS : neffJointProjectionSeparationBits layer width d ≤
      neffJointProjectionSeparationBits layerCap width (.atCap projectionCap) := by
    rw [neffJointProjectionSeparationBits_atCap]
    exact max_le (separation_mono hrf (height_mono hr hW))
      (separation_mono hif (height_mono hi hW))
  refine ⟨hW, hS, ?_, ?_⟩
  · unfold neffJointProjectionGuard coordinateGuardPrecision
    gcongr
  · unfold neffJointProjectionThresholdBits
    gcongr

private theorem size_mono {m n : ℕ} (h : m ≤ n) : m.size ≤ n.size :=
  Nat.size_le.mpr (h.trans_lt (Nat.size_le.mp le_rfl))

private theorem projectionSplitParameterSize_mono
    {degree normalized width precision degreeCap normalizedCap widthCap precisionCap : ℕ}
    (hd : degree ≤ degreeCap) (hn : normalized ≤ normalizedCap) (hw : width ≤ widthCap)
    (hp : precision ≤ precisionCap) :
    (neffProjectionArmShape degree normalized width precision).parameterSize ≤
      (neffProjectionArmShape degreeCap normalizedCap widthCap precisionCap).parameterSize := by
  have hBits := height_mono hd hw
  have hSep := separation_mono hn hBits
  simp only [neffProjectionArmShape, neffInputRecursionBudget, NeffRealSplitShape.parameterSize]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (size_mono hn) 1) (size_mono (Nat.add_le_add_right
      (Nat.add_le_add_right hw 1) 2))) (size_mono (Nat.add_le_add_right hSep 10)))
    (size_mono (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hp hSep) hn) 7)))
      (size_mono (Nat.add_le_add_right hBits 1))

private theorem splitParameterSize_le_header (s : NeffRealSplitShape) :
    s.parameterSize ≤ s.encode.length + 1 := by
  simp only [NeffRealSplitShape.encode, NeffRealSplitShape.parameterSize, pair_length,
    Nat.size_eq_bits_len]
  omega

/-- The maximum projected width and guard choose one short split bound for all joint arms. -/
def neffJointProjectionSplitBound
    (constant power layerCap projectionCap width precision : ℕ) : ℕ :=
  neffProjectionUniformSplitBound constant power projectionCap
    (neffCoordinateWidth layerCap width)
    (neffJointProjectionGuard layerCap width precision (.atCap projectionCap))

/-- Evaluating the split bound on the cap's encoded shape is polynomial time, even in unary. -/
theorem neffJointProjectionSplitBound_unary (constant power : ℕ)
    {layerCap projectionCap width precision : List Bool → ℕ}
    (hLayer : DirectoryNat layerCap) (hProjection : DirectoryNat projectionCap)
    (hWidth : DirectoryNat width) (hPrec : DirectoryNat precision) :
    UnaryFn (fun x => neffJointProjectionSplitBound constant power (layerCap x)
      (projectionCap x) (width x) (precision x)) :=
  neffProjectionUniformSplitBound_unary constant power hProjection
    (neffCoordinateWidth_directory hLayer hWidth)
    (neffJointProjectionGuard_directory hLayer hWidth hPrec
      (neffDegrees_atCap_directory hProjection))

end RelativizedClasses
