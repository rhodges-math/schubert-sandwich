import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelSpec

/-! # Tests selection, assembly: the option slots

Option slot `o = s * 2 ^ q + β` pairs candidate slot `s` with band `β`. Its choice is
`⟨m / 2 ^ c, β⟩` when slot `s` holds `m` and `β < 2 d + 1`, and `none` otherwise. The valid
choices, in slot order, are exactly `rationalNeffSplitOptions`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

/-- The choice of option slot `o` (a natural number index). -/
noncomputable def optionChoiceAt (q c d : ℕ) (slots : Fin (2 ^ candSlotBits q) → Option ℤ) (o : ℕ) :
    Option RationalNeffSplit :=
  if h : o / 2 ^ q < 2 ^ candSlotBits q ∧ o % 2 ^ q < 2 * d + 1 then
    (slots ⟨o / 2 ^ q, h.1⟩).map fun m : ℤ => ⟨(m : ℚ) / 2 ^ c, o % 2 ^ q⟩
  else none

/-- The option slots, indexed by `Fin (2 ^ (candSlotBits q + q))`. -/
noncomputable def optionChoices (q c d : ℕ) (slots : Fin (2 ^ candSlotBits q) → Option ℤ)
    (o : Fin (2 ^ (candSlotBits q + q))) : Option RationalNeffSplit :=
  optionChoiceAt q c d slots o.val

private theorem filterMap_flatten_option {α β : Type*} (l : List (Option α)) (B : α → List β) :
    (l.map fun o => o.elim [] B).flatten = (l.filterMap id).flatMap B := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => simpa using ih
    | some a => simp [ih]

private theorem band_list (q d : ℕ) (hd : 2 * d + 1 ≤ 2 ^ q) (x : ℚ) :
    ((List.ofFn fun j : Fin (2 ^ q) =>
        if j.val < 2 * d + 1 then some (⟨x, j.val⟩ : RationalNeffSplit) else none).filterMap id) =
      (List.range (2 * d + 1)).map fun j => ⟨x, j⟩ := by
  rw [List.ofFn_eq_map, List.filterMap_map]
  have he : (List.finRange (2 ^ q)).map Fin.val = List.range (2 ^ q) :=
    List.map_coe_finRange_eq_range
  have h2 : (List.finRange (2 ^ q)).filterMap
      (id ∘ fun j : Fin (2 ^ q) => if j.val < 2 * d + 1 then some (⟨x, j.val⟩ : RationalNeffSplit)
        else none) =
      ((List.finRange (2 ^ q)).map Fin.val).filterMap
        (fun j : ℕ => if j < 2 * d + 1 then some (⟨x, j⟩ : RationalNeffSplit) else none) := by
    rw [List.filterMap_map]
    rfl
  rw [h2, he]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk, List.range_add, List.filterMap_append]
  have hl : (List.range (2 * d + 1)).filterMap
      (fun j : ℕ => if j < 2 * d + 1 then some (⟨x, j⟩ : RationalNeffSplit) else none) =
      (List.range (2 * d + 1)).map fun j => ⟨x, j⟩ := by
    rw [List.filterMap_eq_map_iff_forall_eq_some]
    intro j hj
    rw [List.mem_range] at hj
    rw [ite_eq_left_iff.mpr (fun h => absurd hj h)]
  have hr : (List.map (fun j => 2 * d + 1 + j) (List.range k)).filterMap
      (fun j : ℕ => if j < 2 * d + 1 then some (⟨x, j⟩ : RationalNeffSplit) else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    rw [ite_eq_right_iff]
    intro h
    omega
  rw [hl, hr, List.append_nil]

/-- The valid option slots list the options in order. -/
theorem optionChoices_list (q c d : ℕ) (hd : 2 * d + 1 ≤ 2 ^ q)
    (slots : Fin (2 ^ candSlotBits q) → Option ℤ) (cands : List ℚ)
    (hc : (List.ofFn slots).filterMap (Option.map fun m : ℤ => (m : ℚ) / 2 ^ c) = cands) :
    (List.ofFn (optionChoices q c d slots)).filterMap id =
      cands.flatMap fun x => (List.range (2 * d + 1)).map fun j => (⟨x,
        j⟩ : RationalNeffSplit) := by
  have hpow : 2 ^ (candSlotBits q + q) = 2 ^ candSlotBits q * 2 ^ q := pow_add 2 _ _
  have e1 : List.ofFn (optionChoices q c d slots) =
      List.ofFn (fun o : Fin (2 ^ candSlotBits q * 2 ^ q) => optionChoiceAt q c d slots o.val) := by
    rw [List.ofFn_congr hpow]
    rfl
  rw [e1, List.ofFn_mul]
  have e2 : (fun i : Fin (2 ^ candSlotBits q) => List.ofFn fun j : Fin (2 ^ q) =>
      optionChoiceAt q c d slots (i.val * 2 ^ q + j.val)) =
      fun i => List.ofFn fun j : Fin (2 ^ q) =>
        if j.val < 2 * d + 1 then (slots i).map (fun m : ℤ => (⟨(m : ℚ) / 2 ^ c,
          j.val⟩ : RationalNeffSplit))
        else none := by
    funext i
    apply List.ofFn_inj.mpr
    funext j
    have hdiv : (i.val * 2 ^ q + j.val) / 2 ^ q = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt j.isLt,
        Nat.zero_add]
    have hmod : (i.val * 2 ^ q + j.val) % 2 ^ q = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    unfold optionChoiceAt
    by_cases hb : j.val < 2 * d + 1
    · have h : (i.val * 2 ^ q + j.val) / 2 ^ q < 2 ^ candSlotBits q ∧
          (i.val * 2 ^ q + j.val) % 2 ^ q < 2 * d + 1 := by
        rw [hdiv, hmod]
        exact ⟨i.isLt, hb⟩
      rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_left hb]
      have he : (⟨(i.val * 2 ^ q + j.val) / 2 ^ q, h.1⟩ : Fin (2 ^ candSlotBits q)) = i :=
        Fin.ext hdiv
      rw [he, hmod]
    · have h : ¬ ((i.val * 2 ^ q + j.val) / 2 ^ q < 2 ^ candSlotBits q ∧
          (i.val * 2 ^ q + j.val) % 2 ^ q < 2 * d + 1) := by
        rw [hmod]
        exact fun h => hb h.2
      rw [dite_eq_right_of_eq_false (eq_false h), ite_eq_right hb]
  rw [e2, List.filterMap_flatten]
  have e3 : (List.ofFn fun i : Fin (2 ^ candSlotBits q) => List.ofFn fun j : Fin (2 ^ q) =>
        if j.val < 2 * d + 1 then (slots i).map (fun m : ℤ => (⟨(m : ℚ) / 2 ^ c,
          j.val⟩ : RationalNeffSplit))
        else none).map
        (List.filterMap id) =
      (List.ofFn slots).map fun o => (o.map fun m : ℤ => (m : ℚ) / 2 ^ c).elim []
        fun x => (List.range (2 * d + 1)).map fun j => (⟨x, j⟩ : RationalNeffSplit) := by
    rw [List.map_ofFn, List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext i
    simp only [Function.comp_apply]
    cases slots i with
    | none =>
      change _ = []
      rw [List.filterMap_eq_nil_iff]
      intro o ho
      rw [List.mem_ofFn] at ho
      obtain ⟨j, rfl⟩ := ho
      split_ifs <;> rfl
    | some m => exact band_list q d hd _
  have e4 := filterMap_flatten_option ((List.ofFn slots).map (Option.map fun m : ℤ =>
    (m : ℚ) / 2 ^ c))
    (fun x => (List.range (2 * d + 1)).map fun j => (⟨x, j⟩ : RationalNeffSplit))
  rw [List.map_map, List.filterMap_map] at e4
  rw [e3]
  exact e4.trans (by rw [← hc]; rfl)

end RelativizedClasses
