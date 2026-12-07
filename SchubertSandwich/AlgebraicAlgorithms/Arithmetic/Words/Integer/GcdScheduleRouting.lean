import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdSchedule

/-! # The coefficient bank keeps the correct operands and mask bits through all routes -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

private theorem gcdDegreePairInputFrame_run {q size : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) :
    let E := gcdDegreePairBank q size
    let K := gcdDegreePairInputFrame q size
    (∀ i : Fin E.width, K.contents input K.depth i.val = E.contents input E.depth i.val) ∧
      (∀ i : Fin (2 * (2 ^ q * 2 ^ q)),
        K.contents input K.depth (E.width + i.val) = input i) := by
  intro E K
  let n := 2 ^ q
  let L := 2 * (n * n)
  let S := bitSource L
  have run := S.routeCarryAlong_contents E L AddressedGate.copy AddressedGate.copy input
  change K.contents input K.depth = _ at run
  have ein : (fun i : Fin E.literalCount => (AddressedGate.copy i.val).eval (S.contents input 0)) =
      input := funext (bitSource_contents input)
  rw [run, ein]
  exact ⟨fun i => E.carryAlong_core _ _ i.isLt, fun i => E.carryAlong_retained _ _ le_rfl i⟩

private theorem gcdDegreePairMaskFrame_run {q size : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) :
    let E := gcdDegreePairBank q size
    let D := pairDegreeMaskSchedule q
    let M := gcdDegreePairMaskFrame q size
    (∀ i : Fin D.width, M.contents input M.depth i.val = D.contents input D.depth i.val) ∧
      (∀ i : Fin E.width, M.contents input M.depth (D.width + i.val) = E.contents input E.depth
        i.val) := by
  intro E D M
  let K := gcdDegreePairInputFrame q size
  obtain ⟨hcore, hhold⟩ := gcdDegreePairInputFrame_run (size := size) input
  have run := K.routeCarryAlong_contents D E.width (fun k => .copy (E.width + k))
    AddressedGate.copy input
  change M.contents input M.depth = _ at run
  have e : (fun i : Fin D.literalCount => (AddressedGate.copy (E.width + i.val)).eval
      (K.contents input K.depth)) = input := funext hhold
  rw [run, e]
  exact ⟨fun i => D.carryAlong_core _ _ i.isLt,
    fun i => (D.carryAlong_retained _ _ le_rfl i).trans (hcore i)⟩

/-- Joined degree-pair bits are conjunctions of the two degree flags. -/
theorem gcdDegreePairJoinedFrame_flags {q size : ℕ}
    (p r : ℤ[X]) (j : Fin (2 ^ (q + q))) :
    let S := gcdDegreePairJoinedFrame q size
    let D := pairDegreeMaskSchedule q
    let input := remainderPairBits p r
    S.contents input S.depth j.val =
      (D.contents input D.depth (j.val / (2 ^ q)) &&
        D.contents input D.depth ((parallelDegreeMask q).width + j.val % (2 ^ q))) := by
  intro S D input
  let E := gcdDegreePairBank q size
  let G := gcdDegreePairMaskFrame q size
  let M := bitSource (2 ^ (q + q))
  obtain ⟨hcore, _⟩ := gcdDegreePairMaskFrame_run (size := size) input
  have run := G.routeCarryAlong_contents M E.width (gcdDegreePairMaskGate q)
    (fun k => .copy (D.width + k)) input
  change S.contents input S.depth = _ at run
  rw [run, M.carryAlong_core _ _ j.isLt, bitSource_contents]
  have hq : j.val < 2 ^ q * 2 ^ q := by rw [← pow_add]; exact j.isLt
  let i := j.val / 2 ^ q
  let k := j.val % 2 ^ q
  have hi : i < 2 ^ q := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr hq
  have hk : k < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos q)
  let W := (parallelDegreeMask q).width
  have hWL : 2 ^ q ≤ W := (parallelDegreeMask q).resultCount_le
  have hWD : 2 * W ≤ D.width := le_max_right _ _
  change (G.contents input G.depth i && G.contents input G.depth (W + k)) = _
  have ha : i < D.width := (hi.trans_le hWL).trans_le ((Nat.le_mul_of_pos_left _
    (by decide)).trans hWD)
  have hb : W + k < D.width := by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hk.trans_le hWL) W)
    rw [← two_mul]
    exact hWD
  rw [hcore ⟨i, ha⟩, hcore ⟨W + k, hb⟩]

/-- Candidate outputs are carried unchanged after the flattened mask. -/
theorem gcdDegreePairJoinedFrame_keep {q size : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) (i : Fin (gcdDegreePairBank q size).width) :
    let S := gcdDegreePairJoinedFrame q size
    let E := gcdDegreePairBank q size
    S.contents input S.depth (2 ^ (q + q) + i.val) = E.contents input E.depth i.val := by
  intro S E
  let G := gcdDegreePairMaskFrame q size
  let D := pairDegreeMaskSchedule q
  let M := bitSource (2 ^ (q + q))
  obtain ⟨_, hhold⟩ := gcdDegreePairMaskFrame_run (size := size) input
  have run := G.routeCarryAlong_contents M E.width (gcdDegreePairMaskGate q)
    (fun k => .copy (D.width + k)) input
  change S.contents input S.depth = _ at run
  rw [run, M.carryAlong_retained _ _ le_rfl i]
  exact hhold i

end RelativizedClasses
