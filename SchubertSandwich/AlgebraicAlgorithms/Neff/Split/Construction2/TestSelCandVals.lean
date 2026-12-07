import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandProgram

/-! # Candidate bank: the register values of one slot

`candVal rec q d r c s i` is the value of register `i` of the arm of slot `s` run on the record
`rec`; the definitions follow the instructions of `candInstrs` one by one. -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

/-! ## Operand constants -/

/-- The value of `slotSigma`. -/
def sigmaVal (s : ℕ) : ℤ :=
  if s % 16 / 5 = 0 then ((0 * 2 ^ 0 : ℕ) : ℤ) else if s % 16 / 5 = 1 then ((1 * 2 ^ 0 : ℕ) : ℤ)
  else -(2 ^ 0 : ℤ)

/-- The value of `slotOff`. -/
def offVal (s : ℕ) : ℤ :=
  if s % 16 % 5 < 2 then -(2 ^ (2 - s % 16 % 5) : ℤ) else (((s % 16 % 5 - 2) * 2 ^ 1 : ℕ) : ℤ)

/-- The value of `slotLo`. -/
def loVal (r c : ℕ) : ℤ := -(2 ^ (r + c - 1) : ℤ)

/-- The value of `slotHi`. -/
def hiVal (r c : ℕ) : ℤ := ((min 1 (r + c) * 2 ^ (r + c - 1) : ℕ) : ℤ)

/-! ## Register values -/

/-- The shifted real part. -/
noncomputable def cU (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ[X] :=
  shiftComp rec d (slotEp q d r c s) (slotEm q d r c s) false

/-- The shifted imaginary part. -/
noncomputable def cV (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ[X] :=
  shiftComp rec d (slotEp q d r c s) (slotEm q d r c s) true

/-- Register 0. -/
noncomputable def cv0 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if (integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s) (2 * d)).det
    ≠ 0 then 1 else 0

/-- Register 1. -/
noncomputable def cv1 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if slotJ q d s = 0 then 0 else (integerRemainderNumerator (cU rec q d r c s) (cV rec q d r c s)
    (slotJ q d s) (2 * d)).coeff (slotJ q d s - 1)

/-- Register 2. -/
noncomputable def cv2 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  (integerRemainderNumerator (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s) (2 * d)).coeff
    (slotJ q d s)

/-- Register 3. -/
noncomputable def cv3 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if slotJ q d s + 1 = d then 1 else
    if (integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s + 1) (2 * d)).det
      ≠ 0 then 1 else 0

/-- Register 4. -/
noncomputable def cv4 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if slotJ q d s + 1 = d then (cU rec q d r c s).coeff (d - 1) else
    (integerRemainderNumerator (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s + 1) (2 *
      d)).coeff (slotJ q d s)

/-- Register 5. -/
noncomputable def cv5 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if slotJ q d s + 1 = d then (cU rec q d r c s).coeff d else
    (integerRemainderNumerator (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s + 1) (2 *
      d)).coeff (slotJ q d s + 1)

/-- Register 6. -/
noncomputable def cv6 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv0 rec q d r c s = 1 ∧ cv3 rec q d r c s = 1 then 1 else 0

/-- Register 7. -/
noncomputable def cv7 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv1 rec q d r c s * cv5 rec q d r c s

/-- Register 8. -/
noncomputable def cv8 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv4 rec q d r c s * cv2 rec q d r c s

/-- Register 9. -/
noncomputable def cv9 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv7 rec q d r c s - cv8 rec q d r c s

/-- Register 10. -/
noncomputable def cv10 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv2 rec q d r c s * cv5 rec q d r c s

/-- Register 11. -/
noncomputable def cv11 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv10 rec q d r c s * cv10 rec q d r c s

/-- Register 12. -/
noncomputable def cv12 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv9 rec q d r c s * cv10 rec q d r c s

/-- Register 13. -/
noncomputable def cv13 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv12 rec q d r c s * ((1 * 2 ^ slotEm q d r c s : ℕ) : ℤ)

/-- Register 14. -/
noncomputable def cv14 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv11 rec q d r c s * ((d * 2 ^ slotEp q d r c s : ℕ) : ℤ)

/-- Register 15. -/
noncomputable def cv15 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv14 rec q d r c s * sigmaVal s

/-- Register 16. -/
noncomputable def cv16 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv13 rec q d r c s + cv15 rec q d r c s

/-- Register 17. -/
noncomputable def cv17 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv11 rec q d r c s * ((1 * 2 ^ (slotEm q d r c s + 1) : ℕ) : ℤ)

/-- Register 18. -/
noncomputable def cv18 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv6 rec q d r c s = 1 then cv16 rec q d r c s else ((0 * 2 ^ 0 : ℕ) : ℤ)

/-- Register 19. -/
noncomputable def cv19 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv6 rec q d r c s = 1 then cv17 rec q d r c s else ((1 * 2 ^ 0 : ℕ) : ℤ)

/-- Register 20. -/
noncomputable def cv20 (rec : GaussianScaledPolynomial) (_q d _r _c _s : ℕ) : ℤ :=
  ((0 * 2 ^ 0 : ℕ) : ℤ) - (rec.numerator.coeff (d - 1)).re

/-- Register 21. -/
noncomputable def cv21 (rec : GaussianScaledPolynomial) (_q d _r _c _s : ℕ) : ℤ :=
  (rec.denominator : ℤ) * ((d * 2 ^ 1 : ℕ) : ℤ)

/-- The floor numerator. -/
noncomputable def numVal (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ := if SlotMean s then
    cv20 rec q d r c s else cv18 rec q d r c s

/-- The floor denominator. -/
noncomputable def denVal (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ := if SlotMean s then
    cv21 rec q d r c s else cv19 rec q d r c s

/-- Register 22. -/
noncomputable def cv22 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  ⌊(2 : ℚ) ^ c * ((numVal rec q d r c s : ℚ) / (denVal rec q d r c s : ℚ))⌋

/-- Register 23. -/
noncomputable def cv23 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv22 rec q d r c s - loVal r c

/-- Register 24. -/
noncomputable def cv24 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv23 rec q d r c s < 0 then loVal r c else cv22 rec q d r c s

/-- Register 25. -/
noncomputable def cv25 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  hiVal r c - cv24 rec q d r c s

/-- Register 26. -/
noncomputable def cv26 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv25 rec q d r c s < 0 then hiVal r c else cv24 rec q d r c s

/-- Register 27. -/
noncomputable def cv27 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv26 rec q d r c s + cv26 rec q d r c s

/-- Register 28. -/
noncomputable def cv28 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv27 rec q d r c s + offVal s

/-- Register 29. -/
noncomputable def cv29 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv28 rec q d r c s + ((1 * 2 ^ 0 : ℕ) : ℤ)

/-- Register 30. -/
noncomputable def cv30 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv28 rec q d r c s + -(2 ^ 0 : ℤ)

/-- Register 31. -/
noncomputable def cv31 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv28 rec q d r c s + -(2 ^ 1 : ℤ)

/-- Register 32. -/
noncomputable def cv32 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  evalNumer rec d c (cv28 rec q d r c s)

/-- Register 33. -/
noncomputable def cv33 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  evalNumer rec d c (cv29 rec q d r c s)

/-- Register 34. -/
noncomputable def cv34 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  evalNumer rec d c (cv30 rec q d r c s)

/-- Register 35. -/
noncomputable def cv35 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv32 rec q d r c s * cv33 rec q d r c s

/-- Register 36. -/
noncomputable def cv36 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  cv32 rec q d r c s * cv34 rec q d r c s

/-- Register 37. -/
noncomputable def cv37 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv32 rec q d r c s ≠ 0 then 1 else 0

/-- Register 38. -/
noncomputable def cv38 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv35 rec q d r c s ≠ 0 then 1 else 0

/-- Register 39. -/
noncomputable def cv39 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv36 rec q d r c s ≠ 0 then 1 else 0

/-- Register 40. -/
noncomputable def cv40 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv36 rec q d r c s < 0 then cv29 rec q d r c s else cv28 rec q d r c s

/-- Register 41. -/
noncomputable def cv41 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv39 rec q d r c s = 1 then cv40 rec q d r c s else cv29 rec q d r c s

/-- Register 42. -/
noncomputable def cv42 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv35 rec q d r c s < 0 then cv30 rec q d r c s else cv41 rec q d r c s

/-- Register 43. -/
noncomputable def cv43 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv38 rec q d r c s = 1 then cv42 rec q d r c s else cv30 rec q d r c s

/-- Register 44. -/
noncomputable def cv44 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv37 rec q d r c s = 1 then cv43 rec q d r c s else cv31 rec q d r c s

/-- Register 45. -/
noncomputable def cv45 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if SlotStatic q d r c s ∧ (SlotMean s ∨ cv6 rec q d r c s = 1) then 1 else 0

/-- Register 46. -/
noncomputable def cv46 (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℤ :=
  if cv45 rec q d r c s = 1 then cv44 rec q d r c s else 0

/-- The register values. -/
noncomputable def candVal (rec : GaussianScaledPolynomial) (q d r c s : ℕ) : ℕ → ℤ
  | 0 => cv0 rec q d r c s
  | 1 => cv1 rec q d r c s
  | 2 => cv2 rec q d r c s
  | 3 => cv3 rec q d r c s
  | 4 => cv4 rec q d r c s
  | 5 => cv5 rec q d r c s
  | 6 => cv6 rec q d r c s
  | 7 => cv7 rec q d r c s
  | 8 => cv8 rec q d r c s
  | 9 => cv9 rec q d r c s
  | 10 => cv10 rec q d r c s
  | 11 => cv11 rec q d r c s
  | 12 => cv12 rec q d r c s
  | 13 => cv13 rec q d r c s
  | 14 => cv14 rec q d r c s
  | 15 => cv15 rec q d r c s
  | 16 => cv16 rec q d r c s
  | 17 => cv17 rec q d r c s
  | 18 => cv18 rec q d r c s
  | 19 => cv19 rec q d r c s
  | 20 => cv20 rec q d r c s
  | 21 => cv21 rec q d r c s
  | 22 => cv22 rec q d r c s
  | 23 => cv23 rec q d r c s
  | 24 => cv24 rec q d r c s
  | 25 => cv25 rec q d r c s
  | 26 => cv26 rec q d r c s
  | 27 => cv27 rec q d r c s
  | 28 => cv28 rec q d r c s
  | 29 => cv29 rec q d r c s
  | 30 => cv30 rec q d r c s
  | 31 => cv31 rec q d r c s
  | 32 => cv32 rec q d r c s
  | 33 => cv33 rec q d r c s
  | 34 => cv34 rec q d r c s
  | 35 => cv35 rec q d r c s
  | 36 => cv36 rec q d r c s
  | 37 => cv37 rec q d r c s
  | 38 => cv38 rec q d r c s
  | 39 => cv39 rec q d r c s
  | 40 => cv40 rec q d r c s
  | 41 => cv41 rec q d r c s
  | 42 => cv42 rec q d r c s
  | 43 => cv43 rec q d r c s
  | 44 => cv44 rec q d r c s
  | 45 => cv45 rec q d r c s
  | 46 => cv46 rec q d r c s
  | _ => 0

end RelativizedClasses
