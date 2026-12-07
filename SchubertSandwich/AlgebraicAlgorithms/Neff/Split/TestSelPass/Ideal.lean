import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.RegisterValues

/-! # Readout of the pass-test registers -/

namespace RelativizedClasses

open Complexity PolynomialSystems

namespace PassData

variable (D : PassData)

/-! ## Reading segments -/

/-- The first segment of the ideal file contains the packed polynomial record. -/
theorem ideal_rec {i : ℕ} (hi : i < scaledPolynomialRecordWidth D.q) :
    D.ideal i = scaledPolynomialRecordBits D.node ⟨i, hi⟩ := by
  unfold ideal; rw [dite_eq_left hi]

/-- The word after the polynomial record contains the center numerator. -/
theorem ideal_m {b : ℕ} (hb : b < 2 ^ D.q) :
    D.ideal (scaledPolynomialRecordWidth D.q + b) = passWB ((D.m : PassWord D.q)) b := by
  unfold ideal
  rw [dite_eq_right (show ¬ (scaledPolynomialRecordWidth D.q + b < scaledPolynomialRecordWidth
    D.q) by pomega)]
  rw [ite_eq_left (show scaledPolynomialRecordWidth D.q + b < scaledPolynomialRecordWidth D.q + 2
    ^ D.q by pomega)]
  congr 1; pomega

/-- The word after the center numerator contains the band index. -/
theorem ideal_band {b : ℕ} (hb : b < 2 ^ D.q) :
    D.ideal (scaledPolynomialRecordWidth D.q + 2 ^ D.q + b) = passWB ((D.band : ℕ) : PassWord
      D.q) b := by
  unfold ideal
  rw [dite_eq_right (show ¬ (scaledPolynomialRecordWidth D.q + 2 ^ D.q + b <
    scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (scaledPolynomialRecordWidth D.q + 2 ^ D.q + b <
    scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_left (show scaledPolynomialRecordWidth D.q + 2 ^ D.q + b < passB1 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the shift and range
difference words. -/
theorem ideal_seg1 {x : ℕ} (hx : x < 5 * 2 ^ D.q) :
    D.ideal (passB1 D.q + x) = D.seg1 x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB1 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB1 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB1 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_left (show passB1 D.q + x < passB2 D.q by pomega)]
  congr 1; pomega

/-- Reading the radius segment gives the corresponding bit of the contour radius fraction. -/
theorem ideal_rad {x : ℕ} (hx : x < 3 * 2 ^ D.q) :
    D.ideal (passB2 D.q + x) = passRB D.q D.radius x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB2 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB2 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB2 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB2 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_left (show passB2 D.q + x < passB3 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the triangle vertex
fraction records. -/
theorem ideal_segV {x : ℕ} (hx : x < 12 * (3 * 2 ^ D.q)) :
    D.ideal (passB3 D.q + x) = D.segV x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB3 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB3 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB3 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB3 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB3 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_left (show passB3 D.q + x < passB4 D.q by pomega)]
  congr 1; pomega

/-- Reading the avoidance segment gives the corresponding contour segment test. -/
theorem ideal_avoid {x : ℕ} (hx : x < 9) :
    D.ideal (passB4 D.q + x) = D.avoidVal x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB4 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB4 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB4 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB4 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB4 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB4 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_left (show passB4 D.q + x < passB5 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the edge endpoint
variation words. -/
theorem ideal_segVar {x : ℕ} (hx : x < 36 * 2 ^ D.q) :
    D.ideal (passB5 D.q + x) = D.segVar x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB5 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB5 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB5 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB5 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB5 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB5 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB5 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_left (show passB5 D.q + x < passB6 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the first oriented edge
difference words. -/
theorem ideal_segL1 {x : ℕ} (hx : x < 18 * 2 ^ D.q) :
    D.ideal (passB6 D.q + x) = D.segL1 x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB6 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB6 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB6 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB6 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB6 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB6 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB6 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB6 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_left (show passB6 D.q + x < passB7 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the partial triangle
difference words. -/
theorem ideal_segL2 {x : ℕ} (hx : x < 6 * 2 ^ D.q) :
    D.ideal (passB7 D.q + x) = D.segL2 x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB7 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB7 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_left (show passB7 D.q + x < passB8 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the final triangle
words. -/
theorem ideal_segT {x : ℕ} (hx : x < 6 * 2 ^ D.q) :
    D.ideal (passB8 D.q + x) = D.segT x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB8 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB8 D.q + x < passB8 D.q) by pomega)]
  rw [ite_eq_left (show passB8 D.q + x < passB9 D.q by pomega)]
  congr 1; pomega

/-- The band flag register records whether the band word is nonzero. -/
theorem ideal_nzb  :
    D.ideal (passB9 D.q) = D.nzb := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB9 D.q < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB9 D.q < passB9 D.q) by pomega)]
  rw [ite_eq_left (show passB9 D.q < passB10 D.q by pomega)]

/-- The triangle sign segment contains the nonnegativity guards. -/
theorem ideal_g {x : ℕ} (hx : x < 6) :
    D.ideal (passB10 D.q + x) = D.g x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB10 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB9 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB10 D.q + x < passB10 D.q) by pomega)]
  rw [ite_eq_left (show passB10 D.q + x < passB11 D.q by pomega)]
  congr 1; pomega

/-- The next guard segment also accounts for a possible zero band. -/
theorem ideal_h {x : ℕ} (hx : x < 6) :
    D.ideal (passB11 D.q + x) = D.h x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB11 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB9 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB10 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB11 D.q + x < passB11 D.q) by pomega)]
  rw [ite_eq_left (show passB11 D.q + x < passB12 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the guarded cone count
words. -/
theorem ideal_segCnt {x : ℕ} (hx : x < 6 * 2 ^ D.q) :
    D.ideal (passB12 D.q + x) = D.segCnt x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB12 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB9 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB10 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB11 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB12 D.q + x < passB12 D.q) by pomega)]
  rw [ite_eq_left (show passB12 D.q + x < passB13 D.q by pomega)]
  congr 1; pomega

/-- At the corresponding register offset, the ideal file gives the bit from the count comparison
words. -/
theorem ideal_segCmp {x : ℕ} (hx : x < 4 * 2 ^ D.q) :
    D.ideal (passB13 D.q + x) = D.segCmp x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB13 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB9 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB10 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB11 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB12 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB13 D.q + x < passB13 D.q) by pomega)]
  rw [ite_eq_left (show passB13 D.q + x < passB14 D.q by pomega)]
  congr 1; pomega

/-- The first two comparison words have their nonzero flags stored in the next segment. -/
theorem ideal_nz {x : ℕ} (hx : x < 2) :
    D.ideal (passB14 D.q + x) = D.nz x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB14 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB9 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB10 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB11 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB12 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB13 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB14 D.q + x < passB14 D.q) by pomega)]
  rw [ite_eq_left (show passB14 D.q + x < passB15 D.q by pomega)]
  congr 1; pomega

/-- The failure segment stores the individual tests for rejection. -/
theorem ideal_y {x : ℕ} (hx : x < 16) :
    D.ideal (passB15 D.q + x) = D.y x := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB15 D.q + x < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB9 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB10 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB11 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB12 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB13 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB14 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB15 D.q + x < passB15 D.q) by pomega)]
  rw [ite_eq_left (show passB15 D.q + x < passB16 D.q by pomega)]
  congr 1; pomega

/-- The last register is the disjunction of all failure flags. -/
theorem ideal_orv : D.ideal (passB16 D.q) = D.orv := by
  unfold ideal
  rw [dite_eq_right (show ¬ (passB16 D.q < scaledPolynomialRecordWidth D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < scaledPolynomialRecordWidth D.q + 2 ^ D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB1 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB2 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB3 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB4 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB5 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB6 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB7 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB8 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB9 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB10 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB11 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB12 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB13 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB14 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB15 D.q) by pomega)]
  rw [ite_eq_right (show ¬ (passB16 D.q < passB16 D.q) by pomega)]
  rw [ite_eq_left rfl]

end PassData

end RelativizedClasses
