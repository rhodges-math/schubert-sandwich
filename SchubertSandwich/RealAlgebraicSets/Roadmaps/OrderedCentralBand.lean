import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedClosedBand
import SchubertSandwich.RealAlgebraicSets.Roadmaps.CentralBandConnectedness
import SchubertSandwich.RealAlgebraicSets.Roadmaps.NestedDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ComponentLocalMinima
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PolynomialBandClosedness

/-! # Removing regular outer portions of a polynomial band -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula PolynomiallyDefinableSet

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  {m n E I : ℕ}

/-- If the left and right portions of a bounded polynomial band are
regular, clipping any component to the central band preserves
definable connectedness. -/
theorem centralTrace_isDefinablyConnected
    (hK : HasQuadraticFactors K) (f : ℝ →+* K) (hf : StrictMono f)
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a l u b : MvPolynomial (Fin m) ℤ) (c : Fin m → K)
    (horder : eval₂Hom (Int.castRingHom K) c a ≤ eval₂Hom (Int.castRingHom K) c l ∧
      eval₂Hom (Int.castRingHom K) c l < eval₂Hom (Int.castRingHom K) c u ∧
      eval₂Hom (Int.castRingHom K) c u ≤ eval₂Hom (Int.castRingHom K) c b)
    (hbound : (basicPolynomialFormula p q).boxBounded.holds c)
    (hleft : eval₂Hom (Int.castRingHom K) c a < eval₂Hom (Int.castRingHom K) c l →
      (polynomialClosedBandRegularity p q g a l).holds c)
    (hright : eval₂Hom (Int.castRingHom K) c u < eval₂Hom (Int.castRingHom K) c b →
      (polynomialClosedBandRegularity p q g u b).holds c)
    (C : PolynomiallyDefinableSet K n)
    (hC : IsDefinableComponent
      {x : Fin n → K | (polynomialClosedBandFormula p q g a b).holds (prependVector c n x)}
        C.points) :
    IsDefinablyConnected (C.points ∩
      {x : Fin n → K | (polynomialClosedBandFormula p q g l u).holds (prependVector c n x)}) := by
  let level (s : MvPolynomial (Fin m) ℤ) := eval₂Hom (Int.castRingHom K) c s
  let G (x : Fin n → K) := eval₂Hom (Int.castRingHom K) (prependVector c n x) g
  let A := {x : Fin n → K | (basicPolynomialFormula p q).holds (prependVector c n x)}
  let band (s t : MvPolynomial (Fin m) ℤ) : PolynomiallyDefinableSet K n :=
    ⟨m, c, polynomialClosedBandFormula p q g s t⟩
  let face (s : MvPolynomial (Fin m) ℤ) : PolynomiallyDefinableSet K n :=
    ⟨m, c, polynomialLevelFormula p q g s⟩
  let L := C.inter (band a l)
  let M := C.inter (band l u)
  let R := C.inter (band u b)
  have hBand (s t : MvPolynomial (Fin m) ℤ) (x : Fin n → K) :
      x ∈ (band s t).points ↔ x ∈ A ∧ G x ∈ Icc (level s) (level t) :=
    holds_polynomialClosedBandFormula p q g s t c x
  have hFace (s : MvPolynomial (Fin m) ℤ) (x : Fin n → K) :
      x ∈ (face s).points ↔ x ∈ A ∧ G x = level s :=
    holds_polynomialLevelFormula p q g s c x
  have hC' : IsDefinableComponent (band a b).points C.points := hC
  have hCcl := hC'.boxClosed_of_boxClosed (boxClosed_polynomialClosedBand p q g a b c)
  have hclosed (s t : MvPolynomial (Fin m) ℤ) :
      boxClosure (C.inter (band s t)).points ⊆ (C.inter (band s t)).points := by
    intro x hx
    apply (mem_inter_iff C (band s t) x).mpr
    refine ⟨hCcl ?_, boxClosed_polynomialClosedBand p q g s t c ?_⟩ <;>
      intro r hr <;> obtain ⟨y, hy, hn⟩ := hx r hr
    · exact ⟨y, ((mem_inter_iff _ _ y).mp hy).1, hn⟩
    · exact ⟨y, ((mem_inter_iff _ _ y).mp hy).2, hn⟩
  obtain ⟨dL, B, hB, hdB, hBu⟩ := exists_finite_definable_component_cover hK L
  obtain ⟨dR, D, hD, hdD, hDu⟩ := exists_finite_definable_component_cover hK R
  have hslice (s t z : MvPolynomial (Fin m) ℤ)
      (hsub : (band s t).points ⊆ (band a b).points)
      (hmark : level z ∈ Icc (level s) (level t))
      (hreg : (polynomialClosedBandRegularity p q g s t).holds c)
      (Y : PolynomiallyDefinableSet K n) (hY : IsDefinableComponent (C.inter (band s t)).points
        Y.points) :
      IsDefinablyConnected (Y.points ∩ (face z).points) := by
    let U := uniformDefinableConnectedCover.{0} (polynomialClosedBandFormula p q g s t)
    let V := uniformDefinableConnectedCover.{0} (polynomialLevelFormula p q g z)
    have hSet : (C.inter (band s t)).points = C.points ∩ (band s t).points :=
      Set.ext (mem_inter_iff C (band s t))
    have hY' : IsDefinableComponent (C.points ∩ (band s t).points) Y.points := hSet ▸ hY
    have hYglobal := hC'.of_nested_component hsub hY' (fun x hx => by
      obtain ⟨P, hxP, hP⟩ := U.exists_component hK c x hx
      exact ⟨P.points, hxP, hP⟩)
    have hh := polynomialClosedBand_compatibility hK f hf p q g s t z c
      ((holds_closedBandMarkedHeight s t z c).mpr hmark) hbound hreg
    exact (regular_clip_component_of_compatibility hK U V c hh _ hYglobal).2.1
  have htraceL (i : Fin dL) : IsDefinablyConnected ((B i).points ∩ M.points) := by
    rcases eq_or_lt_of_le horder.1 with heq | hlt
    · have hsub : (B i).points ⊆ M.points := by
        intro x hx
        obtain ⟨hxC, hxBand⟩ := (mem_inter_iff C (band a l) x).mp ((hB i).1 hx)
        obtain ⟨hxA, hxa, hxl⟩ := (hBand a l x).mp hxBand
        exact (mem_inter_iff C (band l u) x).mpr ⟨hxC,
          (hBand l u x).mpr ⟨hxA, by simpa only [level, ← heq] using hxa, hxl.trans horder.2.1.le⟩⟩
      rw [inter_eq_left.mpr hsub]
      exact (hB i).2.1
    have h := hslice a l l (fun x hx => by
      obtain ⟨hxA, hxa, hxl⟩ := (hBand a l x).mp hx
      exact (hBand a b x).mpr ⟨hxA, hxa, hxl.trans (horder.2.1.le.trans horder.2.2)⟩)
      ⟨horder.1, le_rfl⟩ (hleft hlt) (B i) (hB i)
    have he : (B i).points ∩ M.points = (B i).points ∩ (face l).points := by
      ext x
      apply and_congr_right
      intro hx
      obtain ⟨hxC, hxB⟩ := (mem_inter_iff C (band a l) x).mp ((hB i).1 hx)
      obtain ⟨hxA, _, hxl⟩ := (hBand a l x).mp hxB
      rw [PolynomiallyDefinableSet.mem_inter_iff C (band l u) x, hBand, hFace]
      exact ⟨fun h => ⟨hxA, hxl.antisymm h.2.2.1⟩,
        fun h => ⟨hxC, hxA, h.2.ge, h.2.le.trans horder.2.1.le⟩⟩
    exact he.symm ▸ h
  have htraceR (i : Fin dR) : IsDefinablyConnected ((D i).points ∩ M.points) := by
    rcases eq_or_lt_of_le horder.2.2 with heq | hlt
    · have hsub : (D i).points ⊆ M.points := by
        intro x hx
        obtain ⟨hxC, hxBand⟩ := (mem_inter_iff C (band u b) x).mp ((hD i).1 hx)
        obtain ⟨hxA, hxu, hxb⟩ := (hBand u b x).mp hxBand
        exact (mem_inter_iff C (band l u) x).mpr ⟨hxC,
          (hBand l u x).mpr ⟨hxA, horder.2.1.le.trans hxu, by simpa only [level, heq] using hxb⟩⟩
      rw [inter_eq_left.mpr hsub]
      exact (hD i).2.1
    have h := hslice u b u (fun x hx => by
      obtain ⟨hxA, hxu, hxb⟩ := (hBand u b x).mp hx
      exact (hBand a b x).mpr ⟨hxA, horder.1.trans (horder.2.1.le.trans hxu), hxb⟩)
      ⟨le_rfl, horder.2.2⟩ (hright hlt) (D i) (hD i)
    have he : (D i).points ∩ M.points = (D i).points ∩ (face u).points := by
      ext x
      apply and_congr_right
      intro hx
      obtain ⟨hxC, hxD⟩ := (mem_inter_iff C (band u b) x).mp ((hD i).1 hx)
      obtain ⟨hxA, hxu, _⟩ := (hBand u b x).mp hxD
      rw [PolynomiallyDefinableSet.mem_inter_iff C (band l u) x, hBand, hFace]
      exact ⟨fun h => ⟨hxA, h.2.2.2.antisymm hxu⟩,
        fun h => ⟨hxC, hxA, horder.2.1.le.trans h.2.ge, h.2.le⟩⟩
    exact he.symm ▸ h
  let O : Fin dL ⊕ Fin dR → PolynomiallyDefinableSet K n := Sum.elim B D
  have hCover : C.points = M.points ∪ ⋃ i, (O i).points := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨hxA, hxa, hxb⟩ := (hBand a b x).mp (hC'.1 hx)
      rcases le_or_gt (G x) (level l) with hl | hl
      · have hLx : x ∈ L.points := (mem_inter_iff C (band a l) x).mpr
          ⟨hx, (hBand a l x).mpr ⟨hxA, hxa, hl⟩⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hBu.symm ▸ hLx)
        exact Or.inr ⟨Sum.inl i, hi⟩
      rcases le_or_gt (level u) (G x) with hu | hu
      · have hRx : x ∈ R.points := (mem_inter_iff C (band u b) x).mpr
          ⟨hx, (hBand u b x).mpr ⟨hxA, hu, hxb⟩⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hDu.symm ▸ hRx)
        exact Or.inr ⟨Sum.inr i, hi⟩
      · exact Or.inl ((mem_inter_iff C (band l u) x).mpr
          ⟨hx, (hBand l u x).mpr ⟨hxA, hl.le, hu.le⟩⟩)
    · rintro (h | ⟨i, hi⟩)
      · exact ((mem_inter_iff C (band l u) x).mp h).1
      · cases i with
        | inl i => exact ((mem_inter_iff C (band a l) x).mp ((hB i).1 hi)).1
        | inr i => exact ((mem_inter_iff C (band u b) x).mp ((hD i).1 hi)).1
  have hfar (x : Fin n → K) (hxL : x ∈ L.points) (hxR : x ∈ R.points) : False :=
    (not_le_of_gt horder.2.1) (((hBand u b x).mp ((mem_inter_iff _ _ x).mp hxR).2).2.1.trans
      ((hBand a l x).mp ((mem_inter_iff _ _ x).mp hxL).2).2.2)
  have h := isDefinablyConnected_central_band hK C.points M O hC.2.1 hCover (hclosed l u)
    (fun i => by
      cases i with
      | inl i => exact (hB i).boxClosed_of_boxClosed (hclosed a l)
      | inr i => exact (hD i).boxClosed_of_boxClosed (hclosed u b))
    (Sum.rec htraceL htraceR) (fun i j hne x hx => by
      cases i with
      | inl i =>
        cases j with
        | inl j => exact (hne (congrArg Sum.inl (hdB ((hB i).eq_of_inter (hB j) ⟨x, hx⟩)))).elim
        | inr j => exact (hfar x ((hB i).1 hx.1) ((hD j).1 hx.2)).elim
      | inr i =>
        cases j with
        | inl j => exact (hfar x ((hB j).1 hx.2) ((hD i).1 hx.1)).elim
        | inr j => exact (hne (congrArg Sum.inr (hdD ((hD i).eq_of_inter (hD j) ⟨x, hx⟩)))).elim)
  have hM : M.points = C.points ∩ (band l u).points := Set.ext (mem_inter_iff C (band l u))
  exact hM ▸ h

end RealAlgebraicSets
