import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchAddress

/-! # The numerical decoder gives the fields of the symbolic site -/

namespace RelativizedClasses

open PolynomialSystems

/-- Decoding the ordinal of a projection site recovers its site kind. -/
theorem sturmSiteOrdinalKind_at {cap : ℕ} (site : SturmProjectionSite cap) :
    sturmSiteOrdinalKind cap ((sturmProjectionSiteOrdinal cap).index site).val = site.2.2.1 := by
  apply Fin.ext
  change (sturmSiteOrdinalParts cap ((sturmProjectionSiteOrdinal cap).index site).val).2.2.1 = _
  rw [sturmSiteOrdinalParts_at]

/-- The degree tuple and vanishing flag are read in the same order as the tagged circuit. -/
theorem sturmSiteOrdinalTags_at {cap : ℕ} (site : SturmProjectionSite cap) :
    sturmSiteOrdinalTags cap ((sturmProjectionSiteOrdinal cap).index site).val = site.1.tags := by
  let A := (FiniteOrdinal.fin cap).tuple 8
  let code := ((A.prod FiniteOrdinal.bit).index site.1).val
  let word := (A.index site.1.1).val
  have hWord : code / 2 = word :=
    FiniteOrdinal.prod_index_div_apply A FiniteOrdinal.bit site.1.1 site.1.2
  have hFlag : code % 2 = site.1.2.toNat :=
    FiniteOrdinal.prod_index_mod_apply A FiniteOrdinal.bit site.1.1 site.1.2
  have hZero : decide (site.1.2.toNat = 1) = site.1.2 := by cases site.1.2 <;> rfl
  have hDigit (j : Fin 8) : sturmSiteOrdinalDigit cap 8 word j.val = (site.1.1 j).val :=
    FiniteOrdinal.tuple_index_digit (FiniteOrdinal.fin cap) site.1.1 j
  unfold sturmSiteOrdinalTags
  rw [sturmSiteOrdinalParts_at]
  change SymbolicSturmRow.TarskiTags.mk
    (sturmSiteOrdinalDigit cap 8 (code / 2) 0)
    (sturmSiteOrdinalDigit cap 8 (code / 2) 1)
    (sturmSiteOrdinalDigit cap 8 (code / 2) 2)
    (sturmSiteOrdinalDigit cap 8 (code / 2) 3)
    (sturmSiteOrdinalDigit cap 8 (code / 2) 4)
    (sturmSiteOrdinalDigit cap 8 (code / 2) 5)
    (sturmSiteOrdinalDigit cap 8 (code / 2) 6)
    (sturmSiteOrdinalDigit cap 8 (code / 2) 7) (decide (code % 2 = 1)) = site.1.tags
  rw [hWord, hFlag, hZero]
  let build (d : Fin 8 → ℕ) : SymbolicSturmRow.TarskiTags :=
    ⟨d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, site.1.2⟩
  exact congrArg build (funext hDigit)

/-- Numerical arm and local degrees agree with the symbolic tuple entries. -/
theorem sturmSiteOrdinalFields_at {cap : ℕ} (site : SturmProjectionSite cap) :
    sturmSiteOrdinalFields cap ((sturmProjectionSiteOrdinal cap).index site).val
      = SturmSiteFields.ofSite site := by
  let A := (FiniteOrdinal.fin cap).tuple 2
  let P := (FiniteOrdinal.fin cap).tuple 3
  let arm := (A.index site.2.1).val
  let position := (P.index site.2.2.2.1).val
  have hArm (j : Fin 2) : sturmSiteOrdinalDigit cap 2 arm j.val = (site.2.1 j).val :=
    FiniteOrdinal.tuple_index_digit (FiniteOrdinal.fin cap) site.2.1 j
  have hPos (j : Fin 3) : sturmSiteOrdinalDigit cap 3 position j.val = (site.2.2.2.1 j).val :=
    FiniteOrdinal.tuple_index_digit (FiniteOrdinal.fin cap) site.2.2.2.1 j
  have hZero : decide (site.2.2.2.2.toNat = 1) = site.2.2.2.2 := by cases site.2.2.2.2 <;> rfl
  unfold sturmSiteOrdinalFields
  rw [sturmSiteOrdinalTags_at, sturmSiteOrdinalParts_at]
  change SturmSiteFields.mk site.1.tags
    (sturmSiteOrdinalDigit cap 2 arm 0) (sturmSiteOrdinalDigit cap 2 arm 1)
    (sturmSiteOrdinalDigit cap 3 position 0) (sturmSiteOrdinalDigit cap 3 position 1)
    (sturmSiteOrdinalDigit cap 3 position 2) (decide (site.2.2.2.2.toNat = 1))
      = SturmSiteFields.ofSite site
  rw [hZero]
  let build (a : (Fin 2 → ℕ) × (Fin 3 → ℕ)) : SturmSiteFields :=
    ⟨site.1.tags, a.1 0, a.1 1, a.2 0, a.2 1, a.2 2, site.2.2.2.2⟩
  have hTuple :
      ((fun j : Fin 2 => sturmSiteOrdinalDigit cap 2 arm j.val),
        (fun j : Fin 3 => sturmSiteOrdinalDigit cap 3 position j.val)) =
      ((fun j : Fin 2 => (site.2.1 j).val), (fun j : Fin 3 => (site.2.2.2.1 j).val)) :=
    Prod.ext (funext hArm) (funext hPos)
  exact congrArg build hTuple

end RelativizedClasses
