
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.CandidateMargins
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.ComplexClearance

/-! # A rounded splitting candidate with strict interior and root clearance -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Round the quotient location and its translated locations inside the radius cap,
then apply the sign-based move to each neighboring grid point. -/
noncomputable def roundedSplittingCandidates (p : ℝ[X])
    (point offset cap clearance : ℝ) : List ℝ :=
  (([point, point + offset, point - offset].flatMap fun t =>
    neighboringGridPoints (2 * clearance) (min cap (max (-cap) t))).map
      fun t => moveSplittingPoint p t clearance)

/-- Every point output by the rounded list stays on the finer clearance grid. -/
theorem roundedSplittingCandidates_lattice (p : ℝ[X]) (point offset cap clearance : ℝ)
    {t : ℝ} (ht : t ∈ roundedSplittingCandidates p point offset cap clearance) :
    ∃ k : ℤ, t = (k : ℝ) * clearance := by
  obtain ⟨rounded, hrounded, rfl⟩ := List.mem_map.mp ht
  obtain ⟨raw, _, hraw⟩ := List.mem_flatMap.mp hrounded
  obtain ⟨k, hk⟩ := neighboringGridPoints_lattice _ _ hraw
  rw [hk]
  unfold moveSplittingPoint
  split_ifs
  · refine ⟨2 * k - 2, ?_⟩
    norm_num
    ring
  · refine ⟨2 * k - 1, ?_⟩
    norm_num
    ring
  · refine ⟨2 * k + 1, ?_⟩
    norm_num
    ring
  · refine ⟨2 * k, ?_⟩
    norm_num
    ring

/-- The rounded candidate list contains a point strictly inside the balanced base
and the radius cap, with the asserted complex-root clearance. -/
theorem exists_roundedSplittingCandidate {p : ℝ[X]} (hp : IsCoprime p p.derivative)
    {left right radius cap coordinate quotient offset clearance : ℝ}
    (hclearance : 0 < clearance) (hr : 0 ≤ radius)
    (hsep : ∀ r s : ℂ, (p.map Complex.ofRealHom).eval r = 0 →
      (p.map Complex.ofRealHom).eval s = 0 → r ≠ s → 3 * clearance < ‖r - s‖)
    (hslack : 16 * clearance ≤ cap - radius) (hwidth : 16 * clearance ≤ right - left)
    (ha : left ≤ coordinate) (hb : coordinate ≤ right) (hcoord : |coordinate| ≤ radius)
    (hbase : offset < right - left)
    (hlo : left - offset < quotient) (hhi : quotient < right + offset) :
    ∃ x ∈ roundedSplittingCandidates p quotient offset cap clearance,
      left < x ∧ x < right ∧ |x| < cap ∧
        ∀ r, (p.map Complex.ofRealHom).eval r = 0 → clearance < ‖(x : ℂ) - r‖ := by
  obtain ⟨candidate, hc, hleft, hright⟩ := shifted_candidate_in_base hbase hlo hhi
  have hcap : 0 ≤ cap := by linarith
  have hcell : 0 < 2 * clearance := by linarith
  obtain ⟨hcoordLeft, hcoordRight⟩ := abs_le.mp hcoord
  have hm := clipped_candidate_in_base (point := candidate) hcap (by linarith) (by linarith)
    hleft.le hright.le
  have hmargin : 8 * (2 * clearance) ≤ min right cap - max left (-cap) :=
    clipped_base_width hcell.le hr (by linarith) (by linarith) ha hb hcoord
  obtain ⟨t, ht, hsafe⟩ := neighboringGridPoints_maintain_interior hcell hmargin hm.1 hm.2
  let x := moveSplittingPoint p t clearance
  have hmove : |x - t| ≤ 2 * clearance := moveSplittingPoint_displacement_le p t clearance
    hclearance.le
  obtain ⟨hx₁, hx₂⟩ := hsafe x hmove
  refine ⟨x, ?_, (le_max_left _ _).trans_lt hx₁, hx₂.trans_le (min_le_left _ _),
    abs_lt.mpr ⟨(le_max_right _ _).trans_lt hx₁, hx₂.trans_le (min_le_right _ _)⟩, ?_⟩
  · exact List.mem_map.mpr ⟨t, List.mem_flatMap.mpr ⟨candidate, hc, ht⟩, rfl⟩
  · exact fun r hroot => moveSplittingPoint_clears_complexRoots hp hclearance hsep hroot

end PolynomialSystems
