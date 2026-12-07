import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.Shape

/-! # Compact computation of the joint arm's parameters and split shapes -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Both pairs of degree numerals are available on the compact arm address. -/
structure NeffJointProjectionDegreeDirectory (degrees : List Bool → NeffJointProjectionDegrees) :
    Prop where
  realDegree : DirectoryNat (fun x => (degrees x).realDegree)
  realFactorDegree : DirectoryNat (fun x => (degrees x).realFactorDegree)
  imagDegree : DirectoryNat (fun x => (degrees x).imagDegree)
  imagFactorDegree : DirectoryNat (fun x => (degrees x).imagFactorDegree)

/-- A static arm with all four degrees set to the cap gives the maximal parameters. -/
def NeffJointProjectionDegrees.atCap (cap : ℕ) : NeffJointProjectionDegrees :=
  ⟨cap, cap, cap, cap⟩

/-- The cap is written in each of the four fields. -/
theorem neffDegrees_atCap_directory {cap : List Bool → ℕ} (hCap : DirectoryNat cap) :
    NeffJointProjectionDegreeDirectory (fun x => .atCap (cap x)) :=
  ⟨hCap, hCap, hCap, hCap⟩

/-- The coordinate determinant coefficient width is computed in compact binary. -/
theorem neffCoordinateWidth_directory {degree width : List Bool → ℕ}
    (hd : DirectoryNat degree) (hw : DirectoryNat width) :
    DirectoryNat (fun x => neffCoordinateWidth (degree x) (width x)) := by
  let twice := hd.add hd
  let triple := (DirectoryNat.constant 3).mul hd
  exact (twice.pow 2).add (((hd.mul hd).add hw |>.add triple).mul twice)

private theorem neffArmSeparationBits_directory {width degree normalized : List Bool → ℕ}
    (hw : DirectoryNat width) (hd : DirectoryNat degree) (hn : DirectoryNat normalized) :
    DirectoryNat (fun x => neffProjectionArmSeparationBits (width x) (degree x) (normalized
      x)) := by
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let bits := hw.add (((hd.add ((hw.add one).mul hd)).add one).mul hd)
  exact (bits.mul hn).add ((bits.add ((bits.add two).mul hn)).mul hn)

/-- The shared separation takes the maximum of the two static arm computations. -/
theorem neffJointSeparationBits_directory {degree width : List Bool → ℕ}
    (hDegree : DirectoryNat degree) (hWidth : DirectoryNat width)
    {d : List Bool → NeffJointProjectionDegrees} (h : NeffJointProjectionDegreeDirectory d) :
    DirectoryNat (fun x => neffJointProjectionSeparationBits (degree x) (width x) (d x)) := by
  let W := neffCoordinateWidth_directory hDegree hWidth
  exact (neffArmSeparationBits_directory W h.realDegree h.realFactorDegree).max
    (neffArmSeparationBits_directory W h.imagDegree h.imagFactorDegree)

/-- The two circuits use one compact guard-precision value. -/
theorem neffJointProjectionGuard_directory {degree width precision : List Bool → ℕ}
    (hDegree : DirectoryNat degree) (hWidth : DirectoryNat width) (hPrec : DirectoryNat precision)
    {d : List Bool → NeffJointProjectionDegrees} (h : NeffJointProjectionDegreeDirectory d) :
    DirectoryNat (fun x => neffJointProjectionGuard (degree x) (width x) (precision x) (d x)) :=
  (((hDegree.add (.constant 1)).mul
    (((neffJointSeparationBits_directory hDegree hWidth h).add hWidth).add (.constant 5)))
    |>.add hPrec)

/-- The dyadic exponent is obtained by multiplying one separation margin by the layer degree. -/
theorem neffJointThresholdBits_directory {degree width : List Bool → ℕ}
    (hDegree : DirectoryNat degree) (hWidth : DirectoryNat width)
    {d : List Bool → NeffJointProjectionDegrees} (h : NeffJointProjectionDegreeDirectory d) :
    DirectoryNat (fun x => neffJointProjectionThresholdBits (degree x) (width x) (d x)) :=
  ((neffJointSeparationBits_directory hDegree hWidth h).add (.constant 1)).mul hDegree

end RelativizedClasses
