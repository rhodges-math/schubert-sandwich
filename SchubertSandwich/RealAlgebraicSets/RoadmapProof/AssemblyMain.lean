import SchubertSandwich.RealAlgebraicSets.RoadmapProof.AssemblyArcs
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SphereLift
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Assembly: a roadmap of coordinate arcs gives short component paths

The component is lifted to the unit sphere in one more dimension, where the zero set is bounded
and a
roadmap through the two lifted points exists. A chain of roadmap arcs joins the lifted points.
Projection forgets the added coordinate, stays in the original component, and does not
increase
length.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set
open scoped ENNReal

/-- Forgetting the added coordinate of a piecewise smooth path keeps it piecewise smooth and does
not
increase its length. -/
theorem PiecewisePath.sphereProjection {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    {T : Set (EuclideanSpace ℝ (Fin k))} {x y : EuclideanSpace ℝ (Fin (k + 1))} {L : ℝ≥0∞}
    (h : PiecewisePath S x y L) (hST : MapsTo RealAlgebraicSets.sphereProjection S T) :
    PiecewisePath T (RealAlgebraicSets.sphereProjection x)
      (RealAlgebraicSets.sphereProjection y) L := by
  obtain ⟨f, fc, fm, f0, f1, fv, K, hK, fs⟩ := h
  have hlip := RealAlgebraicSets.lipschitzWith_one_sphereProjection (k := k)
  have hsmooth : ContDiff ℝ 1 (RealAlgebraicSets.sphereProjection (k := k)) := by
    refine (contDiff_piLp 2).2 fun i => ?_
    exact contDiff_piLp_apply (p := 2) (i := i.succ)
  refine ⟨RealAlgebraicSets.sphereProjection ∘ f, hlip.continuous.comp_continuousOn fc,
    hST.comp fm, by simp [f0], by simp [f1], ?_, K, hK, fun t ht htK =>
      hsmooth.comp_contDiffAt t (fs t ht htK)⟩
  refine ((hlip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (mapsTo_univ _ _)).trans ?_
  simpa using fv

/-- The bound arithmetic: the lifted roadmap has dimension `k + 1` and degree `max (2 * d) 4`,
at most
`3 * B` arcs of degree `B`, each of length at most `(k + 1) * (2 * B)`. -/
theorem assembly_bound_le (k d c : ℕ) :
    3 * roadmapPathBound (k + 1) (max (2 * d) 4) c *
        ((k + 1) * (2 * roadmapPathBound (k + 1) (max (2 * d) 4) c)) ≤
      roadmapPathBound k d (2 * c + 3) := by
  unfold roadmapPathBound
  have ha2 : 2 ≤ max 2 d := le_max_left _ _
  have hb2 : 2 ≤ max 2 k := le_max_left _ _
  have hbase : max 2 (max (2 * d) 4) * max 2 (k + 1) ≤ 4 * (max 2 d * max 2 k) := by
    have h1 : max 2 (max (2 * d) 4) ≤ 2 * max 2 d := by omega
    have h2 : max 2 (k + 1) ≤ 2 * max 2 k := by omega
    calc _ ≤ (2 * max 2 d) * (2 * max 2 k) := Nat.mul_le_mul h1 h2
      _ = 4 * (max 2 d * max 2 k) := by ring
  have hkb : k ≤ max 2 k := le_max_right _ _
  generalize max 2 d = a at ha2 hbase ⊢
  generalize max 2 k = b at hb2 hbase hkb ⊢
  generalize max 2 (max (2 * d) 4) * max 2 (k + 1) = base at hbase ⊢
  have hN4 : 4 ≤ a * b := by nlinarith
  have hkN : k ≤ a * b := hkb.trans (Nat.le_mul_of_pos_left b (by omega))
  generalize a * b = N at hN4 hkN hbase ⊢
  have hNe : 4 * N ≤ (4 * N) ^ (c + 1) :=
    calc 4 * N = (4 * N) ^ 1 := (pow_one _).symm
      _ ≤ (4 * N) ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : 2 ^ base ^ c ≤ 2 ^ (4 * N) ^ (c + 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    calc base ^ c ≤ (4 * N) ^ c := Nat.pow_le_pow_left hbase c
      _ ≤ (4 * N) ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (4 * N) ^ (c + 1) * 4 ≤ (N * N) ^ (c + 1) * N :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right N hN4) _) hN4
  generalize (4 * N) ^ (c + 1) = e at hNe hB h4 ⊢
  have hk : k + 1 ≤ 2 ^ e :=
    (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hexp : 3 * e + 3 ≤ (N * N) ^ (c + 1) * N := by omega
  calc 3 * 2 ^ base ^ c * ((k + 1) * (2 * 2 ^ base ^ c))
      ≤ 4 * 2 ^ e * (2 ^ e * (2 * 2 ^ e)) := by
        gcongr
        omega
    _ = 2 ^ (3 * e + 3) := by ring
    _ ≤ 2 ^ (N ^ (2 * c + 3)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        refine hexp.trans (le_of_eq ?_)
        ring

/-- **Assembly.** The roadmap statement for bounded real algebraic sets gives short piecewise smooth
paths in every component contained in the unit ball. -/
theorem componentPathLength_of_roadmapArcs (h : RoadmapArcs) : ComponentPathLength := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨2 * c + 3, fun k d p hp start finish hstart hfinish hball => ?_⟩
  have hq : (sphereLiftPolynomial p 1).totalDegree ≤ max (2 * d) 4 :=
    (totalDegree_sphereLiftPolynomial_le p 1).trans (by omega)
  have hWb : algebraicZeroSet (sphereLiftPolynomial p 1) ⊆ Metric.closedBall 0 1 := by
    simpa using sphereLiftPolynomial_zeroSet_subset_ball p 1
  have hWbdd : Bornology.IsBounded (algebraicZeroSet (sphereLiftPolynomial p 1)) :=
    Metric.isBounded_closedBall.subset hWb
  have hnorm : ‖start‖ ≤ 1 := by
    simpa using hball (mem_connectedComponentIn hstart)
  have hx' : upperSphereLift 1 start ∈ algebraicZeroSet (sphereLiftPolynomial p 1) :=
    upperSphereLift_mem_zeroSet p zero_le_one hstart hnorm
  have hy'C := upperSphereLift_mem_connectedComponentIn p zero_le_one hstart hfinish hball
  have hy' : upperSphereLift 1 finish ∈ algebraicZeroSet (sphereLiftPolynomial p 1) :=
    connectedComponentIn_subset _ _ hy'C
  obtain ⟨m, arcs, hm, hsub, hA, hconn⟩ := hc (k + 1) (max (2 * d) 4) (sphereLiftPolynomial p 1)
    hq hWbdd {upperSphereLift 1 start, upperSphereLift 1 finish} (by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      exacts [hx', hy'])
  have hpath := piecewisePath_of_arcs arcs hsub hWb hx' (hA (by simp)) (hA (by simp)) hy'C
    (hconn _ hx')
  have hproj := hpath.sphereProjection (sphereProjection_mapsTo_component p 1 hx')
  simp only [sphereProjection_upperSphereLift] at hproj
  apply PiecewisePath.nonempty_boundedSmoothPath
  refine hproj.mono subset_rfl ?_
  have hcard : ({upperSphereLift 1 start, upperSphereLift 1 finish} :
      Finset (EuclideanSpace ℝ (Fin (k + 1)))).card ≤ 2 := Finset.card_le_two
  have hm3 : m ≤ 3 * roadmapPathBound (k + 1) (max (2 * d) 4) c :=
    hm.trans (Nat.mul_le_mul_right _ (by omega))
  exact_mod_cast (Nat.mul_le_mul_right _ hm3).trans (assembly_bound_le k d c)

end RealAlgebraicSets.RoadmapProof
