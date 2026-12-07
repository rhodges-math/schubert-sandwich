import SchubertSandwich.SchubertIntersections.PencilSchubertSupport
import SchubertSandwich.SchubertIntersections.MonkShortIncidences

/-! # Comparison of the complex and algebraic pencil incidences -/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert.FinPermutation

private theorem pencil_incidence_cell_lengths {n : ℕ}
    (u v w a b c : Equiv.Perm (Fin n))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (ha : a ≤ᴮ u) (hb : b ≤ᴮ v) (hc : c ≤ᴮ w)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (P : CoordinateFlag ℂ n) (hx : P ∈ schubertIntersectionSet a b c gh) :
    length u ≤ length a + 1 ∧ length v ≤ length b + 1 ∧ length w ≤ length c + 1 := by
  have hmin : 2 * length (Fin.revPerm : Equiv.Perm (Fin n)) ≤
      length a + length b + length c := by
    by_contra! hdim'
    rw [shortIntersection_empty gh hshort a b c hdim'] at hx
    exact hx
  have ha' := length_le_of_strongBruhatLE ha
  have hb' := length_le_of_strongBruhatLE hb
  have hc' := length_le_of_strongBruhatLE hc
  omega

/-- When shorter strata are absent, membership in the algebraic Schubert incidence at a
complex pencil point agrees with membership in the analytic Schubert intersection. -/
theorem pencilAmbientPoint_mem_incidence {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (t : ℂ) (P : CoordinateFlag ℂ n) :
    pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∈
      (incidenceIdeal (schubertVariety (Polynomial ℂ) n u) (schubertVariety (Polynomial ℂ) n v)
        (schubertVariety (Polynomial ℂ) n w)).support ↔ P ∈ schubertIntersectionSet u v w gh := by
  let R := Polynomial ℂ
  let : Algebra R ℂ := (Polynomial.evalRingHom t).toAlgebra
  let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  let q := pencilAmbientPoint t P gh
  let P₂ := inverseTranslateSecond n (P, gh)
  let P₃ := inverseTranslateThird n (P, gh)
  have h₁ : flagProjection R n (q pt) = pencilFlagPoint t P pt :=
    congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme R n => f pt)
      (pencilAmbientPoint_flag t P gh)
  have h₂ : translated₂ R n (q pt) = pencilFlagPoint t P₂ pt :=
    congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme R n => f pt)
      (pencilAmbientPoint_translated₂ t P gh)
  have h₃ : translated₃ R n (q pt) = pencilFlagPoint t P₃ pt :=
    congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme R n => f pt)
      (pencilAmbientPoint_translated₃ t P gh)
  change q pt ∈ (incidenceIdeal (schubertVariety R n u) (schubertVariety R n v)
    (schubertVariety R n w)).support ↔ _
  rw [mem_incidenceIdeal_support, h₁, h₂, h₃]
  obtain ⟨a, x, hx⟩ := exists_cellFlag_eq P
  obtain ⟨b, y, hy⟩ := exists_cellFlag_eq P₂
  obtain ⟨c, z, hz⟩ := exists_cellFlag_eq P₃
  have hbase : P ∈ schubertIntersectionSet a b c gh := by
    change P ∈ schubertSet a ∧ P₂ ∈ schubertSet b ∧ P₃ ∈ schubertSet c
    exact ⟨hx ▸ cellFlag_mem_schubertSet a x, hy ▸ cellFlag_mem_schubertSet b y,
      hz ▸ cellFlag_mem_schubertSet c z⟩
  have hlen := fun ha hb hc =>
    pencil_incidence_cell_lengths u v w a b c hdim ha hb hc gh hshort P hbase
  constructor
  · rintro ⟨hP, hP₂, hP₃⟩
    have ha := pencilFlagPoint_bruhatLE t a u x (hx.symm ▸ hP)
    have hb := pencilFlagPoint_bruhatLE t b v y (hy.symm ▸ hP₂)
    have hc := pencilFlagPoint_bruhatLE t c w z (hz.symm ▸ hP₃)
    obtain ⟨hLa, hLb, hLc⟩ := hlen ha hb hc
    change P ∈ schubertSet u ∧ P₂ ∈ schubertSet v ∧ P₃ ∈ schubertSet w
    exact ⟨hx ▸ cellPoint_mem_schubert_short (R := ℂ) ha hLa x,
      hy ▸ cellPoint_mem_schubert_short (R := ℂ) hb hLb y,
      hz ▸ cellPoint_mem_schubert_short (R := ℂ) hc hLc z⟩
  · intro hP
    have ha := cellFlag_bruhatLE_of_mem_schubertSet a u x (hx.symm ▸ hP.1)
    have hb := cellFlag_bruhatLE_of_mem_schubertSet b v y (hy.symm ▸ hP.2.1)
    have hc := cellFlag_bruhatLE_of_mem_schubertSet c w z (hz.symm ▸ hP.2.2)
    obtain ⟨hLa, hLb, hLc⟩ := hlen ha hb hc
    exact ⟨hx ▸ cellPoint_mem_schubert_short (R := R) ha hLa x,
      hy ▸ cellPoint_mem_schubert_short (R := R) hb hLb y,
      hz ▸ cellPoint_mem_schubert_short (R := R) hc hLc z⟩

/-- A complex parameter is exceptional exactly when a flag of its analytic pencil member
lies outside the algebraic regular region. -/
theorem pencilExceptionalValues_iff_flag {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (t : ℂ) :
    t ∈ pencilExceptionalValues u v w cut hdim gh ↔
      ∃ P : CoordinateFlag ℂ n, P ∈ schubertIntersectionSet u v w gh ∧
        P ∈ pluckerPencilSet v w cut (gh.1⁻¹).val (gh.2⁻¹).val t ∧
        pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∉
          pencilRegularRegion u v w cut hdim := by
  rw [pencilExceptionalValues_mem_iff]
  change (pencilEvaluation t ≫ pencilParameterLine gh) (IsLocalRing.closedPoint ℂ) ∈
    Set.range ((pencilBadIdeal u v w cut hdim).subschemeι ≫ parameters (Polynomial ℂ) n) ↔ _
  rw [pencilSubschemeProjection_mem_range]
  apply exists_congr
  intro P
  let q := pencilAmbientPoint t P gh
  let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  let J := Scheme.IdealSheafData.vanishingIdeal
    ⟨(pencilRegularRegion u v w cut hdim)ᶜ,
      (isOpen_pencilRegularRegion u v w cut hdim).isClosed_compl⟩
  have hinc := pencilAmbientPoint_mem_incidence u v w hdim gh hshort t P
  have hz : q pt ∈ (pencilIdeal (Polynomial ℂ) v w cut Polynomial.X).support ↔
      P ∈ pluckerPencilSet v w cut (gh.1⁻¹).val (gh.2⁻¹).val t := by
    change q pt ∈ ((pencilIdeal (Polynomial ℂ) v w cut Polynomial.X).support : Set _) ↔ _
    rw [pencilIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact pencilAmbientPoint_mem_zeroLocus v w cut t P gh
  have hreg : q pt ∈ J.support ↔ q pt ∉ pencilRegularRegion u v w cut hdim := by
    change q pt ∈ (J.support : Set _) ↔ _
    exact (Iff.of_eq (congrArg (fun S : Set _ => q pt ∈ S)
      (Scheme.IdealSheafData.coe_support_vanishingIdeal _))).trans Iff.rfl
  change q pt ∈ (pencilBadIdeal u v w cut hdim).support ↔ _
  rw [pencilBadIdeal, pencilIncidenceIdeal, Scheme.IdealSheafData.support_sup,
    Scheme.IdealSheafData.support_sup]
  exact ((hinc.and hz).and hreg).trans and_assoc

end SchubertIntersections.AlgebraicIncidence
