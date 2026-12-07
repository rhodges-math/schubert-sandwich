import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectoryTuple

/-! # Decode an augmented site ordinal into arithmetic degree fields -/

namespace RelativizedClasses

open PolynomialSystems

/-- Split the tag, arm, operation kind, position tuple and vanishing flag. -/
def sturmSiteOrdinalParts (cap address : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let tail := cap ^ 3 * 2
  let armStride := 13 * tail
  let tagStride := cap ^ 2 * armStride
  let armWord := address % tagStride
  let kindWord := armWord % armStride
  let positionWord := kindWord % tail
  (address / tagStride, armWord / armStride, (kindWord / tail) % 13, positionWord / 2,
    positionWord % 2)

/-- The split decodes the same right-low product components as the symbolic site ordinal. -/
theorem sturmSiteOrdinalParts_at {cap : ℕ} (site : SturmProjectionSite cap) :
    sturmSiteOrdinalParts cap ((sturmProjectionSiteOrdinal cap).index site).val =
      (((((FiniteOrdinal.fin cap).tuple 8).prod FiniteOrdinal.bit).index site.1).val,
        (((FiniteOrdinal.fin cap).tuple 2).index site.2.1).val, site.2.2.1.val,
        (((FiniteOrdinal.fin cap).tuple 3).index site.2.2.2.1).val, site.2.2.2.2.toNat) := by
  rcases site with ⟨tags, arm, kind, position, zero⟩
  let C := FiniteOrdinal.fin cap
  let A := (C.tuple 8).prod FiniteOrdinal.bit
  let B := C.tuple 2
  let K := FiniteOrdinal.fin 13
  let P := C.tuple 3
  let T := P.prod FiniteOrdinal.bit
  let V := K.prod T
  let U := B.prod V
  let address := ((A.prod U).index (tags, arm, kind, position, zero)).val
  let u := (U.index (arm, kind, position, zero)).val
  let v := (V.index (kind, position, zero)).val
  let t := (T.index (position, zero)).val
  have hTag : address / (cap ^ 2 * (13 * (cap ^ 3 * 2))) = (A.index tags).val :=
    FiniteOrdinal.prod_index_div_apply A U tags (arm, kind, position, zero)
  have hArmWord : address % (cap ^ 2 * (13 * (cap ^ 3 * 2))) = u :=
    FiniteOrdinal.prod_index_mod_apply A U tags (arm, kind, position, zero)
  have hArm : u / (13 * (cap ^ 3 * 2)) = (B.index arm).val :=
    FiniteOrdinal.prod_index_div_apply B V arm (kind, position, zero)
  have hKindWord : u % (13 * (cap ^ 3 * 2)) = v :=
    FiniteOrdinal.prod_index_mod_apply B V arm (kind, position, zero)
  have hKind : v / (cap ^ 3 * 2) = kind.val :=
    FiniteOrdinal.prod_index_div_apply K T kind (position, zero)
  have hPosWord : v % (cap ^ 3 * 2) = t :=
    FiniteOrdinal.prod_index_mod_apply K T kind (position, zero)
  have hPos : t / 2 = (P.index position).val :=
    FiniteOrdinal.prod_index_div_apply P FiniteOrdinal.bit position zero
  have hZero : t % 2 = zero.toNat :=
    FiniteOrdinal.prod_index_mod_apply P FiniteOrdinal.bit position zero
  change sturmSiteOrdinalParts cap address =
    ((A.index tags).val, (B.index arm).val, kind.val, (P.index position).val, zero.toNat)
  simp only [sturmSiteOrdinalParts, hTag, hArmWord, hArm, hKindWord, hKind, hPosWord, hPos, hZero,
    Nat.mod_eq_of_lt kind.isLt]

/-- The digit convention treats the first entry as the highest radix place. -/
def sturmSiteOrdinalDigit (cap length word digit : ℕ) : ℕ :=
  word / cap ^ (length - (digit + 1)) % cap

/-- Decode all eight preprocessing degrees and the dividend's vanishing bit. -/
def sturmSiteOrdinalTags (cap address : ℕ) : SymbolicSturmRow.TarskiTags :=
  let tag := (sturmSiteOrdinalParts cap address).1
  let digit := sturmSiteOrdinalDigit cap 8 (tag / 2)
  ⟨digit 0, digit 1, digit 2, digit 3, digit 4, digit 5, digit 6, digit 7, decide (tag % 2 = 1)⟩

/-- The operation kind is available as a bounded numerical address. -/
def sturmSiteOrdinalKind (cap address : ℕ) : Fin 13 :=
  ⟨(sturmSiteOrdinalParts cap address).2.2.1, Nat.mod_lt _ (by decide)⟩

/-- The local and terminal degree fields are read without expanding any polynomial row. -/
def sturmSiteOrdinalFields (cap address : ℕ) : SturmSiteFields :=
  let parts := sturmSiteOrdinalParts cap address
  let arm := sturmSiteOrdinalDigit cap 2 parts.2.1
  let position := sturmSiteOrdinalDigit cap 3 parts.2.2.2.1
  ⟨sturmSiteOrdinalTags cap address, arm 0, arm 1, position 0, position 1, position 2,
    decide (parts.2.2.2.2 = 1)⟩

end RelativizedClasses
