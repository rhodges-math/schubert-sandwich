import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandShift
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelSpec

/-! # Tests selection, candidate bank: the slot layout of the candidate list

Slot `s = 16 g + pt`. Group `g = 0` holds the 15 rounded points around the mean; group
`g = 1 + e · 2 ^ q + t` holds the 15 rounded points around the quotient root of the shifted pair
with exponent `-(c + d) + e` at degree `d - 1 - t` (if present). Point `pt = 5 p + i` is the
`i`-th grid point near the `p`-th of `t, t + o, t - o`, after the clearance move. -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

/-! ## One rounded block -/

/-- The grid index of the clipped point (cell `2 · 2 ^ -c`). -/
noncomputable def gridIndex (r c : ℕ) (t : ℚ) : ℤ :=
  ⌊min ((2 : ℚ) ^ r) (max (-(2 : ℚ) ^ r) t) / (2 * (1 / 2 : ℚ) ^ c)⌋

/-- The clearance move on numerators over `2 ^ c`. -/
noncomputable def moveNumer (P : ℚ[X]) (c : ℕ) (m : ℤ) : ℤ :=
  if P.eval ((m : ℚ) / 2 ^ c) = 0 then m - 2
  else if P.eval ((m : ℚ) / 2 ^ c) * P.eval (((m : ℚ) + 1) / 2 ^ c) ≤ 0 then m - 1
  else if P.eval ((m : ℚ) / 2 ^ c) * P.eval (((m : ℚ) - 1) / 2 ^ c) ≤ 0 then m + 1
  else m

/-- The numerator of point `pt` of the block around `t` with offset `o`. -/
noncomputable def blockNumer (P : ℚ[X]) (r c : ℕ) (t o : ℚ) (pt : ℕ) : ℤ :=
  moveNumer P c (2 * gridIndex r c ([t, t + o, t - o].getD (pt / 5) t) + 2 * ((pt % 5 : ℕ) : ℤ) - 4)

/-- Moving a candidate on the rational grid agrees with moving its signed numerator. -/
theorem move_eq (P : ℚ[X]) (c : ℕ) (m : ℤ) :
    rationalMoveSplittingPoint P ((m : ℚ) / 2 ^ c) ((1 / 2 : ℚ) ^ c) = (moveNumer P c m : ℚ)
      / 2 ^ c := by
  have hδ : (1 / 2 : ℚ) ^ c = 1 / 2 ^ c := by rw [div_pow, one_pow]
  have h1 : (m : ℚ) / 2 ^ c + (1 / 2) ^ c = ((m : ℚ) + 1) / 2 ^ c := by rw [hδ]; ring
  have h2 : (m : ℚ) / 2 ^ c - (1 / 2) ^ c = ((m : ℚ) - 1) / 2 ^ c := by rw [hδ]; ring
  unfold rationalMoveSplittingPoint moveNumer
  rw [h1, h2]
  split_ifs <;> (try rw [hδ]) <;> push_cast <;> ring

private theorem grid_eq (c : ℕ) (z : ℚ) :
    rationalNeighboringGridPoints (2 * (1 / 2 : ℚ) ^ c) z =
      (List.range 5).map fun i : ℕ =>
        ((2 * ⌊z / (2 * (1 / 2 : ℚ) ^ c)⌋ + 2 * (i : ℤ) - 4 : ℤ) : ℚ) / 2 ^ c := by
  have hδ : (1 / 2 : ℚ) ^ c = 1 / 2 ^ c := by rw [div_pow, one_pow]
  have hc : (2 : ℚ) ^ c ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold rationalNeighboringGridPoints
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hδ] <;> push_cast <;> field_simp <;> ring

private theorem three_flatMap {β : Type*} (x0 x1 x2 : ℚ) (h : ℚ → ℕ → β) :
    [x0, x1, x2].flatMap (fun x => (List.range 5).map (h x)) =
      (List.range 15).map (fun pt => h ([x0, x1, x2].getD (pt / 5) x0) (pt % 5)) := by
  rfl

/-- The fifteen rounded rational candidates agree with the decoded block numerators in order. -/
theorem rounded_eq_block (P : ℚ[X]) (r c : ℕ) (t o : ℚ) :
    rationalRoundedSplittingCandidates P t o ((2 : ℚ) ^ r) ((1 / 2 : ℚ) ^ c) =
      (List.range 15).map (fun pt => (blockNumer P r c t o pt : ℚ) / 2 ^ c) := by
  unfold rationalRoundedSplittingCandidates
  simp only [grid_eq]
  rw [three_flatMap, List.map_map]
  apply List.map_congr_left
  intro pt _
  simp only [Function.comp_apply, move_eq, blockNumer, gridIndex]

/-! ## Slots -/

/-- The mean point of the candidate list. -/
noncomputable def meanPoint (P : ℚ[X]) : ℚ := -P.nextCoeff / P.natDegree

/-- The exponent of a root group. -/
def slotExponent (c d e : ℕ) : ℤ := -((c + d : ℕ) : ℤ) + e

/-- The roots of one root group, in list order of its degree slots. -/
noncomputable def groupRoot (P : ℚ[X]) (c e t : ℕ) : Option ℚ :=
  quotientRootAt (shiftU P (slotExponent c P.natDegree e)) (shiftV P (slotExponent c P.natDegree e))
    (P.natDegree - 1 - t)

/-- The value of slot `s`. -/
noncomputable def slotValue (q : ℕ) (P : ℚ[X]) (r c s : ℕ) : Option ℤ :=
  if s % 16 < 15 then
    if s / 16 = 0 then some (blockNumer P r c (meanPoint P) 0 (s % 16))
    else if (s / 16 - 1) / 2 ^ q < r + c + P.natDegree + 2 ∧ (s / 16 - 1) % 2 ^ q < P.natDegree then
      (groupRoot P c ((s / 16 - 1) / 2 ^ q) ((s / 16 - 1) % 2 ^ q)).map fun t =>
        blockNumer P r c t (P.natDegree * 2 ^ slotExponent c P.natDegree ((s / 16 - 1) / 2
          ^ q)) (s % 16)
    else none
  else none

/-- The candidate slots. -/
noncomputable def candidateSlots (q : ℕ) (P : ℚ[X]) (r c : ℕ) (s : Fin (2 ^ candSlotBits q)) :
    Option ℤ :=
  slotValue q P r c s.val

/-! ## The list -/

private theorem range_mul_flatMap (G B : ℕ) :
    List.range (G * B) = (List.range G).flatMap fun g => (List.range B).map fun pt =>
      g * B + pt := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

private theorem filterMap_flatMap' {α β γ : Type*} (l : List α) (f : α → List β)
    (g : β → Option γ) :
    (l.flatMap f).filterMap g = l.flatMap fun a => (f a).filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.filterMap_append, ih, List.flatMap_cons]

private theorem flatMap_filterMap' {α β γ : Type*} (l : List α) (f : α → Option β)
    (g : β → List γ) :
    (l.filterMap f).flatMap g = l.flatMap fun a => ((f a).map g).getD [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons, List.flatMap_cons]
    cases h : f a with
    | none => simpa using ih
    | some b => simp [ih]

private theorem flatMap_nil_of {α β : Type*} (l : List α) (f : α → List β) (h : ∀ a ∈ l, f a = []) :
    l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

/-- One group of sixteen slots. -/
private noncomputable def groupList (q : ℕ) (P : ℚ[X]) (r c g : ℕ) : List ℚ :=
  (List.range 16).filterMap fun pt =>
    (slotValue q P r c (g * 16 + pt)).map fun m : ℤ => (m : ℚ) / 2 ^ c

private theorem groupList_eq (q : ℕ) (P : ℚ[X]) (r c g : ℕ) :
    groupList q P r c g =
      if g = 0 then (List.range 15).map (fun pt => (blockNumer P r c (meanPoint P) 0 pt
        : ℚ) / 2 ^ c)
      else if (g - 1) / 2 ^ q < r + c + P.natDegree + 2 ∧ (g - 1) % 2 ^ q < P.natDegree then
        ((groupRoot P c ((g - 1) / 2 ^ q) ((g - 1) % 2 ^ q)).map fun t =>
          (List.range 15).map fun pt =>
            (blockNumer P r c t (P.natDegree * 2 ^ slotExponent c P.natDegree ((g - 1) / 2
              ^ q)) pt : ℚ) /
              2 ^ c).getD []
      else [] := by
  unfold groupList
  rw [List.range_succ, List.filterMap_append]
  have h15 : slotValue q P r c (g * 16 + 15) = none := by
    unfold slotValue
    rw [ite_eq_right (by omega)]
  have hdiv (pt : ℕ) (hpt : pt < 16) : (g * 16 + pt) / 16 = g := by omega
  have hmod (pt : ℕ) (hpt : pt < 16) : (g * 16 + pt) % 16 = pt := by omega
  simp only [List.filterMap_cons, h15, Option.map_none, List.filterMap_nil, List.append_nil]
  split_ifs with h0 hin
  · rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro pt hpt
    have hpt' : pt < 15 := List.mem_range.mp hpt
    unfold slotValue
    rw [hmod pt (by omega), hdiv pt (by omega), ite_eq_left hpt', ite_eq_left h0]
    rfl
  · cases hr : groupRoot P c ((g - 1) / 2 ^ q) ((g - 1) % 2 ^ q) with
    | none =>
      apply List.filterMap_eq_nil_iff.mpr
      intro pt hpt
      have hpt' : pt < 15 := List.mem_range.mp hpt
      unfold slotValue
      rw [hmod pt (by omega), hdiv pt (by omega), ite_eq_left hpt', ite_eq_right h0,
        ite_eq_left hin, hr]
      rfl
    | some t =>
      rw [Option.map_some, Option.getD_some, ← List.filterMap_eq_map]
      apply List.filterMap_congr
      intro pt hpt
      have hpt' : pt < 15 := List.mem_range.mp hpt
      unfold slotValue
      rw [hmod pt (by omega), hdiv pt (by omega), ite_eq_left hpt', ite_eq_right h0,
        ite_eq_left hin, hr]
      rfl
  · apply List.filterMap_eq_nil_iff.mpr
    intro pt hpt
    have hpt' : pt < 15 := List.mem_range.mp hpt
    unfold slotValue
    rw [hmod pt (by omega), hdiv pt (by omega), ite_eq_left hpt', ite_eq_right h0, ite_eq_right hin]
    rfl

private theorem ofFn_val {α : Type*} (N : ℕ) (f : ℕ → α) :
    List.ofFn (fun s : Fin N => f s.val) = (List.range N).map f := by
  apply List.ext_getElem <;> simp

private theorem split2 {β : Type*} (A B : ℕ) (f : ℕ → List β) :
    (List.range (A + B)).flatMap f =
      (List.range A).flatMap f ++ (List.range B).flatMap (fun x => f (A + x)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

private theorem split3 {β : Type*} (A B : ℕ) (f : ℕ → List β) :
    (List.range (1 + (A + B))).flatMap f =
      f 0 ++ ((List.range A).flatMap (fun x => f (1 + x)) ++
        (List.range B).flatMap (fun x => f (1 + (A + x)))) := by
  rw [split2, List.range_one, List.flatMap_singleton, split2]

/-- Filtering and decoding the candidate slots gives the prescribed Neff candidate list. -/
theorem candidateSlots_list (q : ℕ) (P : ℚ[X]) (r c : ℕ) (hd : 2 ≤ P.natDegree)
    (hq : P.natDegree + r + c + 4 ≤ 2 ^ q) :
    (List.ofFn (candidateSlots q P r c)).filterMap (Option.map fun m : ℤ => (m : ℚ) / 2 ^ c) =
      rationalNeffSplittingCandidates P (-((c + P.natDegree : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ)
        ((2 : ℚ) ^ r) ((1 / 2 : ℚ) ^ c) := by
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  have hn0 : 0 < 2 ^ q := Nat.two_pow_pos q
  have hN : 2 ^ candSlotBits q = (1 + ((r + c + P.natDegree + 2) * 2 ^ q +
      (2 * 2 ^ q * 2 ^ q - 1 - (r + c + P.natDegree + 2) * 2 ^ q))) * 16 := by
    have hn2 : 2 ^ candSlotBits q = 2 * 2 ^ q * 2 ^ q * 16 := by
      simp only [candSlotBits]; rw [show 2 * q + 5 = 1 + q + q + 4 by omega]; ring
    have h2 : (r + c + P.natDegree + 2) * 2 ^ q ≤ 2 ^ q * 2 ^ q :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 0 < 2 ^ q * 2 ^ q := Nat.mul_pos hn0 hn0
    rw [hn2]
    congr 1
    rw [Nat.mul_assoc 2]
    omega
  have hL : (List.ofFn (candidateSlots q P r c)).filterMap (Option.map fun m : ℤ =>
    (m : ℚ) / 2 ^ c) =
      (List.range (2 ^ candSlotBits q)).filterMap
        (fun s => (slotValue q P r c s).map fun m : ℤ => (m : ℚ) / 2 ^ c) := by
    unfold candidateSlots
    rw [ofFn_val, List.filterMap_map]
    rfl
  rw [hL, hN, range_mul_flatMap, filterMap_flatMap']
  simp only [List.filterMap_map]
  change (List.range _).flatMap (groupList q P r c) = _
  rw [split3, groupList_eq, ite_eq_left rfl, ← rounded_eq_block]
  rw [flatMap_nil_of (List.range (2 * 2 ^ q * 2 ^ q - 1 - (r + c + P.natDegree + 2) * 2 ^
    q)) _ ?tail,
    List.append_nil]
  case tail =>
    intro x hx
    have hx' : x < 2 * 2 ^ q * 2 ^ q - 1 - (r + c + P.natDegree + 2) * 2 ^ q := List.mem_range.mp hx
    have hk : r + c + P.natDegree + 2 ≤ (1 + ((r + c + P.natDegree + 2) * 2 ^ q + x) - 1) /
      2 ^ q := by
      rw [Nat.le_div_iff_mul_le hn0]; omega
    rw [groupList_eq, ite_eq_right (by omega), ite_eq_right (fun h => by omega)]
  unfold rationalNeffSplittingCandidates
  congr 1
  have htoNat : (((r + 1 : ℕ) : ℤ) - -((c + P.natDegree : ℕ) : ℤ) + 1).toNat =
      r + c + P.natDegree + 2 := by omega
  rw [htoNat, range_mul_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro e he
  have he' : e < r + c + P.natDegree + 2 := List.mem_range.mp he
  rw [List.flatMap_map, show 2 ^ q = P.natDegree + (2 ^ q - P.natDegree) by omega, split2,
    flatMap_nil_of (List.range (2 ^ q - P.natDegree)) _ ?tail2, List.append_nil, ← show 2 ^ q
      = P.natDegree + (2 ^ q - P.natDegree) by omega]
  case tail2 =>
    intro x hx
    have hx' : x < 2 ^ q - P.natDegree := List.mem_range.mp hx
    have hm : (1 + (e * (P.natDegree + (2 ^ q - P.natDegree)) + (P.natDegree + x)) - 1) %
        (P.natDegree + (2 ^ q - P.natDegree)) = P.natDegree + x := by
      rw [show 1 + (e * (P.natDegree + (2 ^ q - P.natDegree)) + (P.natDegree + x)) - 1 =
          (P.natDegree + x) + (P.natDegree + (2 ^ q - P.natDegree)) * e by ring_nf; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [show P.natDegree + (2 ^ q - P.natDegree) = 2 ^ q by omega] at hm ⊢
    rw [groupList_eq, ite_eq_right (by omega), ite_eq_right (fun h => by omega)]
  dsimp only
  rw [rationalDyadicShiftQuotientCandidates_eq,
    determinantLinearQuotientRoots_slots (shiftU_ne_zero _ hP) (shiftV_ne_zero _ (by omega))
      (by rw [shiftU_natDegree _ hP, shiftV_natDegree _ (by omega)]; omega),
    shiftU_natDegree _ hP, flatMap_filterMap']
  apply List.flatMap_congr
  intro t ht
  have ht' : t < P.natDegree := List.mem_range.mp ht
  have hdiv : (1 + (e * 2 ^ q + t) - 1) / 2 ^ q = e := by
    rw [show 1 + (e * 2 ^ q + t) - 1 = t + 2 ^ q * e by ring_nf; omega,
      Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (1 + (e * 2 ^ q + t) - 1) % 2 ^ q = t := by
    rw [show 1 + (e * 2 ^ q + t) - 1 = t + 2 ^ q * e by ring_nf; omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [groupList_eq, ite_eq_right (by omega), hdiv, hmod, ite_eq_left ⟨he', ht'⟩]
  have hE : -((c + P.natDegree : ℕ) : ℤ) + Int.ofNat e = slotExponent c P.natDegree e := rfl
  rw [hE]
  unfold groupRoot
  cases quotientRootAt (shiftU P (slotExponent c P.natDegree e))
      (shiftV P (slotExponent c P.natDegree e)) (P.natDegree - 1 - t) with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    rw [rounded_eq_block]

/-! ## Bound -/

/-- The clamped grid index lies between the stated signed powers of two. -/
theorem gridIndex_bound (r c : ℕ) (t : ℚ) :
    -(2 : ℤ) ^ (r + c) - 1 ≤ gridIndex r c t ∧ gridIndex r c t ≤ (2 : ℤ) ^ (r + c) := by
  have key : ∀ z : ℚ, -(2 : ℚ) ^ r ≤ z → z ≤ 2 ^ r →
      -(2 : ℤ) ^ (r + c) - 1 ≤ ⌊z / (2 * (1 / 2 : ℚ) ^ c)⌋ ∧
        ⌊z / (2 * (1 / 2 : ℚ) ^ c)⌋ ≤ (2 : ℤ) ^ (r + c) := by
    intro z hz2 hz1
    have hcell : (2 * (1 / 2 : ℚ) ^ c) = 2 / 2 ^ c := by rw [div_pow, one_pow]; ring
    have hy : z / (2 * (1 / 2 : ℚ) ^ c) = z * 2 ^ c / 2 := by rw [hcell]; field_simp
    have hp : (0 : ℚ) < 2 ^ c := by positivity
    have h0 : (0 : ℚ) ≤ 2 ^ r * 2 ^ c := by positivity
    have hup : z / (2 * (1 / 2 : ℚ) ^ c) ≤ 2 ^ (r + c) := by
      rw [hy, pow_add]
      have : z * 2 ^ c ≤ 2 ^ r * 2 ^ c := mul_le_mul_of_nonneg_right hz1 hp.le
      linarith
    have hlo : -(2 : ℚ) ^ (r + c) ≤ z / (2 * (1 / 2 : ℚ) ^ c) := by
      rw [hy, pow_add]
      have : -(2 : ℚ) ^ r * 2 ^ c ≤ z * 2 ^ c := mul_le_mul_of_nonneg_right hz2 hp.le
      linarith
    constructor
    · rw [Int.le_floor]; push_cast; linarith
    · rw [Int.floor_le_iff]; push_cast; linarith
  exact key _ (le_min (neg_le_self (by positivity)) (le_max_left _ _)) (min_le_left _ _)

/-- Every moved numerator in a candidate block fits the radius and clearance bound. -/
theorem blockNumer_bound (P : ℚ[X]) (r c : ℕ) (t o : ℚ) (pt : ℕ) :
    |blockNumer P r c t o pt| ≤ 2 ^ (r + c + 4) := by
  have hg := gridIndex_bound r c ([t, t + o, t - o].getD (pt / 5) t)
  have hi : ((pt % 5 : ℕ) : ℤ) ≤ 4 := by have := Nat.mod_lt pt (by decide : 0 < 5); omega
  have hi0 : (0 : ℤ) ≤ ((pt % 5 : ℕ) : ℤ) := by positivity
  have hp : (2 : ℤ) ^ (r + c + 4) = 16 * 2 ^ (r + c) := by rw [pow_add]; ring
  have h1 : (1 : ℤ) ≤ 2 ^ (r + c) := one_le_pow₀ (by decide)
  set m := 2 * gridIndex r c ([t, t + o, t - o].getD (pt / 5) t) + 2 * ((pt % 5 : ℕ) : ℤ) - 4
  have hm1 : m ≤ 2 * 2 ^ (r + c) + 4 := by omega
  have hm2 : -(2 * 2 ^ (r + c)) - 6 ≤ m := by omega
  unfold blockNumer
  rw [abs_le, hp]
  unfold moveNumer
  split_ifs <;> constructor <;> omega

/-- Every present candidate slot fits the signed center numerator bound. -/
theorem slotValue_bound {q : ℕ} {P : ℚ[X]} {r c s : ℕ} {m : ℤ} (h : slotValue q P r c s = some m) :
    |m| ≤ 2 ^ (r + c + 4) := by
  unfold slotValue at h
  split_ifs at h
  · obtain rfl := Option.some_injective _ h
    exact blockNumer_bound _ _ _ _ _ _
  · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact blockNumer_bound _ _ _ _ _ _

end RelativizedClasses
