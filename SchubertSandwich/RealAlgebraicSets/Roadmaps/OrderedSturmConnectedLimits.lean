import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableSeparation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableIntersections
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableTubes
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmLimitDefinability
import Mathlib.Tactic.Ring

/-! # Connectedness of bounded definable standard-part limits -/
namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- A set is relatively open in the given set for the coordinate box neighborhoods. -/
def BoxOpenWithin (base region : Set (Fin n → K)) : Prop :=
  ∀ x ∈ base ∩ region, ∃ r > 0, ∀ y ∈ base, (∀ i, |y i - x i| < r) → y ∈ region

/-- A definably connected set has no separation by relatively open definable sets. -/
def IsDefinablyConnected (base : Set (Fin n → K)) : Prop :=
  base.Nonempty ∧ ∀ U V : PolynomiallyDefinableSet K n,
    BoxOpenWithin base U.points → BoxOpenWithin base V.points →
    base ⊆ U.points ∪ V.points → Disjoint (base ∩ U.points) (base ∩ V.points) →
    (base ∩ U.points).Nonempty → (base ∩ V.points).Nonempty → False

omit [IsStrictOrderedRing K] in
private theorem boxClosure_mono {A B : Set (Fin n → K)} (h : A ⊆ B) :
    boxClosure A ⊆ boxClosure B := by
  intro x hx r hr
  obtain ⟨y, hy, hnear⟩ := hx r hr
  exact ⟨y, h hy, hnear⟩

omit [IsStrictOrderedRing K] in
private theorem closed_trace_of_open_complement {base U V : Set (Fin n → K)}
    (hbase : boxClosure base ⊆ base)
    (hV : BoxOpenWithin base V) (hcover : base ⊆ U ∪ V)
    (hdisjoint : Disjoint (base ∩ U) (base ∩ V)) :
    boxClosure (base ∩ U) ⊆ base ∩ U := by
  intro x hx
  have hb : x ∈ base := hbase (boxClosure_mono inter_subset_left hx)
  refine ⟨hb, ?_⟩
  rcases hcover hb with hu | hv
  · exact hu
  · obtain ⟨r, hr, h⟩ := hV x ⟨hb, hv⟩
    obtain ⟨y, hy, hnear⟩ := hx r hr
    exact (Set.disjoint_left.mp hdisjoint hy ⟨hy.1, h y hy.1 hnear⟩).elim

private theorem boxNeighborhood_openWithin (T : PolynomiallyDefinableSet K n)
    (r : K) (base : Set (Fin n → K)) :
    BoxOpenWithin base (T.boxNeighborhood r).points := by
  classical
  intro x hx
  obtain ⟨hr, a, ha, hd⟩ := (T.mem_boxNeighborhood_iff r x).mp hx.2
  let s := insert r (Finset.univ.image fun i : Fin n => r - |a i - x i|)
  have hs : s.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
  let δ := s.min' hs
  have hδ : 0 < δ := by
    rcases Finset.mem_insert.mp (s.min'_mem hs) with he | he
    · change 0 < s.min' hs
      rwa [he]
    · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp he
      change 0 < s.min' hs
      rw [← heq]
      exact sub_pos.mpr (hd i)
  have hgap (i : Fin n) : δ ≤ r - |a i - x i| :=
    s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨δ, hδ, fun y _ hxy => (T.mem_boxNeighborhood_iff r y).mpr ⟨hr, a, ha, fun i => ?_⟩⟩
  calc
    |a i - y i| = |(a i - x i) + (x i - y i)| := by rw [sub_add_sub_cancel]
    _ ≤ |a i - x i| + |x i - y i| := abs_add_le _ _
    _ < r := by
      have hi := hxy i
      rw [abs_sub_comm (y i) (x i)] at hi
      linarith [hgap i]

private theorem map_absolute {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (f : K →+* L) (hf : StrictMono f) (a : K) : f |a| = |f a| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using hf.monotone h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using hf.monotone h), map_neg]

variable [IsRealClosed K]

/-- The closed definable standard-part image of a uniformly bounded
definably connected set is definably connected. -/
theorem isDefinablyConnected_standardPart (hK : HasQuadraticFactors K)
    (S : PolynomiallyDefinableSet (InfinitesimalField K) n)
    (P : PolynomiallyDefinableSet K n)
    (hP : P.points = standardPartImage (infinitesimalFieldConstant K) S.points)
    (hclosed : boxClosure P.points ⊆ P.points)
    (hconn : IsDefinablyConnected S.points)
    {R : K} (hR : 0 < R)
    (hbounded : ∀ z ∈ S.points, ∀ i, |z i| ≤ infinitesimalFieldConstant K R) :
    IsDefinablyConnected P.points := by
  let f := infinitesimalFieldConstant K
  have hf : StrictMono f := infinitesimalFieldConstant_strictMono K
  have hL := hasQuadraticFactors_infinitesimalField hK
  have hstd (z) (hz : z ∈ S.points) : ∃ x : Fin n → K, x ∈ P.points ∧
      ∀ i, InfinitesimalOver f (z i - f (x i)) := by
    obtain ⟨x, hx⟩ := exists_standardPart_of_bounded_vector hK z
      (fun i => ⟨R, hR, hbounded z hz i⟩)
    exact ⟨x, hP.symm ▸ ⟨z, hz, hx⟩, hx⟩
  obtain ⟨z, hz⟩ := hconn.1
  obtain ⟨x, hx, _⟩ := hstd z hz
  refine ⟨⟨x, hx⟩, ?_⟩
  intro U V hU hV hcover hdisj hUne hVne
  let A := P.inter U
  let B := P.inter V
  have hA : A.points = P.points ∩ U.points := Set.ext (P.mem_inter_iff U)
  have hB : B.points = P.points ∩ V.points := Set.ext (P.mem_inter_iff V)
  have hAc : boxClosure A.points ⊆ A.points :=
    hA.symm ▸ closed_trace_of_open_complement hclosed hV hcover hdisj
  have hBc : boxClosure B.points ⊆ B.points :=
    hB.symm ▸ closed_trace_of_open_complement hclosed hU (by rwa [union_comm]) hdisj.symm
  have hAB : Disjoint A.points B.points := hA.symm ▸ hB.symm ▸ hdisj
  have hbound (x : Fin n → K) (hx : x ∈ A.points) (i : Fin n) : |x i| < R + 1 := by
    have hxP := (P.mem_inter_iff U x).mp hx |>.1
    rw [hP] at hxP
    obtain ⟨w, hw, hnear⟩ := hxP
    apply hf.lt_iff_lt.mp
    rw [map_absolute f hf, map_add]
    calc
      |f (x i)| = |w i + (f (x i) - w i)| := by congr 1; ring
      _ ≤ |w i| + |f (x i) - w i| := abs_add_le _ _
      _ < f R + f 1 := add_lt_add_of_le_of_lt (hbounded w hw i)
        (by rw [abs_sub_comm]; exact hnear i 1 zero_lt_one)
  obtain ⟨δ, hδ, hsep⟩ := exists_separating_box_radius hK A B hAc hBc hAB
    (add_pos hR zero_lt_one) hbound
  have hsep' : f δ ∉ (nearPairRadii (A.mapParameters f) (B.mapParameters f)).scalars := by
    rw [← mapParameters_nearPairRadii]
    exact mt ((nearPairRadii A B).mem_mapParameters_scalars_iff hK hL f hf δ).mp hsep
  let r := f (δ / 3)
  have hr : 0 < r := by simpa only [map_zero] using hf (div_pos hδ (by norm_num : (0 : K) < 3))
  let UL := (A.mapParameters f).boxNeighborhood r
  let VL := (B.mapParameters f).boxNeighborhood r
  have hcoverL : S.points ⊆ UL.points ∪ VL.points := by
    intro w hw
    obtain ⟨y, hy, hnear⟩ := hstd w hw
    have hy' (i : Fin n) : |f (y i) - w i| < r := by
      rw [abs_sub_comm]
      exact hnear i (δ / 3) (div_pos hδ (by norm_num))
    rcases hcover hy with hyU | hyV
    · have hyA := (P.mem_inter_iff U y).mpr ⟨hy, hyU⟩
      have hA' := (A.mem_mapParameters_iff hK hL f hf y).mpr hyA
      exact Or.inl ((mem_boxNeighborhood_iff _ _ _).mpr ⟨hr, f ∘ y, hA', hy'⟩)
    · have hyB := (P.mem_inter_iff V y).mpr ⟨hy, hyV⟩
      have hB' := (B.mem_mapParameters_iff hK hL f hf y).mpr hyB
      exact Or.inr ((mem_boxNeighborhood_iff _ _ _).mpr ⟨hr, f ∘ y, hB', hy'⟩)
  have hdisjL : Disjoint (S.points ∩ UL.points) (S.points ∩ VL.points) := by
    apply Set.disjoint_left.mpr
    intro z hzU hzV
    obtain ⟨_, a, ha, hza⟩ := (mem_boxNeighborhood_iff _ _ _).mp hzU.2
    obtain ⟨_, b, hb, hzb⟩ := (mem_boxNeighborhood_iff _ _ _).mp hzV.2
    apply hsep'
    apply (mem_nearPairRadii_iff _ _ _).mpr
    refine ⟨b, hb, a, ha, fun i => ?_⟩
    calc
      |b i - a i| = |(b i - z i) + (z i - a i)| := by rw [sub_add_sub_cancel]
      _ ≤ |b i - z i| + |z i - a i| := abs_add_le _ _
      _ < r + r := add_lt_add (hzb i) (by rw [abs_sub_comm]; exact hza i)
      _ < f δ := by change f (δ / 3) + f (δ / 3) < f δ; rw [← map_add]; exact hf (by linarith)
  have hopen (T : PolynomiallyDefinableSet K n)
      (hne : T.points.Nonempty) (hT : T.points ⊆ P.points) :
      (S.points ∩ ((T.mapParameters f).boxNeighborhood r).points).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hxP := hT hx
    rw [hP] at hxP
    obtain ⟨w, hw, hnear⟩ := hxP
    refine ⟨w, hw, (mem_boxNeighborhood_iff _ _ _).mpr
      ⟨hr, f ∘ x, (T.mem_mapParameters_iff hK hL f hf x).mpr hx, fun i => ?_⟩⟩
    rw [Function.comp_apply, abs_sub_comm]
    exact hnear i (δ / 3) (div_pos hδ (by norm_num))
  exact hconn.2 UL VL (boxNeighborhood_openWithin _ _ _) (boxNeighborhood_openWithin _ _ _)
    hcoverL hdisjL (hopen A (hA.symm ▸ hUne) (hA.symm ▸ inter_subset_left))
    (hopen B (hB.symm ▸ hVne) (hB.symm ▸ inter_subset_left))

end RealAlgebraicSets
