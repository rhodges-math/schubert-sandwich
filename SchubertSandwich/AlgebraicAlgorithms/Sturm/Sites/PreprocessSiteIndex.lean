import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Key

/-! # Locate each preprocessing sign inside the projected query block -/

namespace RelativizedClasses

open PolynomialSystems

/-- The packed low bits specify zero for the derivative, test and dividend. -/
def sturmPreprocessZero (key check : ℕ) : Bool :=
  if check = 1 ∨ check = 2 then decide (key / 2 % 2 = 1)
  else if check = 4 ∨ check = 5 then decide (key % 2 = 1)
  else if check = 7 then decide (key / 4 % 2 = 1)
  else false

private theorem derivativeFlag_address {e : ℕ} (a : SturmPreprocessKey e) :
    decide ((sturmPreprocessKeyAddress a).val / 2 % 2 = 1) = a.2.1 := by
  rw [sturmPreprocessKeyAddress_val]
  rcases a with ⟨⟨tag, z⟩, d, t⟩
  have ht : t.toNat < 2 := by cases t <;> decide
  cases d
  · exact decide_eq_false (by change ¬ (_ * 8 + (4 * z.toNat + 2 * 0 + t.toNat)) / 2 % 2 = 1; omega)
  · exact decide_eq_true (by change (_ * 8 + (4 * z.toNat + 2 * 1 + t.toNat)) / 2 % 2 = 1; omega)

private theorem testFlag_address {e : ℕ} (a : SturmPreprocessKey e) :
    decide ((sturmPreprocessKeyAddress a).val % 2 = 1) = a.2.2 := by
  rw [sturmPreprocessKeyAddress_val]
  rcases a with ⟨⟨tag, z⟩, d, t⟩
  cases t
  · exact decide_eq_false (by change ¬ (_ * 8 + (4 * z.toNat + 2 * d.toNat + 0)) % 2 = 1; omega)
  · exact decide_eq_true (by change (_ * 8 + (4 * z.toNat + 2 * d.toNat + 1)) % 2 = 1; omega)

private theorem dividendFlag_address {e : ℕ} (a : SturmPreprocessKey e) :
    decide ((sturmPreprocessKeyAddress a).val / 4 % 2 = 1) = a.1.2 := by
  rw [sturmPreprocessKeyAddress_val]
  rcases a with ⟨⟨tag, z⟩, d, t⟩
  have hd : d.toNat < 2 := by cases d <;> decide
  have ht : t.toNat < 2 := by cases t <;> decide
  cases z
  · exact decide_eq_false (by change ¬ (_ * 8 + (4 * 0 + 2 * d.toNat + t.toNat)) / 4 % 2 = 1; omega)
  · exact decide_eq_true (by change (_ * 8 + (4 * 1 + 2 * d.toNat + t.toNat)) / 4 % 2 = 1; omega)

/-- A preprocessing address returns the corresponding vanishing flag for each check that uses one,
and false for the other checks. -/
theorem sturmPreprocessZero_address {e : ℕ} (a : SturmPreprocessKey e) (check : ℕ) :
    sturmPreprocessZero (sturmPreprocessKeyAddress a).val check =
      if check = 1 ∨ check = 2 then a.2.1
      else if check = 4 ∨ check = 5 then a.2.2
      else if check = 7 then a.1.2
      else false := by
  simp only [sturmPreprocessZero, derivativeFlag_address, testFlag_address, dividendFlag_address]

/-- Only the two common-factor tests use the second-row flag of the projection site. -/
def sturmPreprocessSiteFlag (key check : ℕ) : Bool :=
  if check = 2 ∨ check = 5 then sturmPreprocessZero key check else false

/-- All other site coordinates are fixed to zero except for the first position. -/
def sturmPreprocessSiteAddress (e key check j : ℕ) : ℕ :=
  let cap := 2 ^ e
  let tail := cap ^ 3 * 2
  key / 4 * (cap ^ 2 * (13 * tail)) +
    sturmPreprocessKind check * tail + j * cap ^ 2 * 2 + (sturmPreprocessSiteFlag key check).toNat

private theorem productAddress {A B : Type*} (a : FiniteOrdinal A) (b : FiniteOrdinal B)
    (x : A) (y : B) :
    ((a.prod b).index (x, y)).val = (a.index x).val * b.size + (b.index y).val := by
  change (b.index y).val + b.size * (a.index x).val = _
  rw [Nat.mul_comm b.size, Nat.add_comm]

private theorem boundedTagAddress {e : ℕ} (a : SturmPreprocessKey e) :
    (sturmPreprocessKeyAddress a).val / 4 =
      ((((FiniteOrdinal.fin (2 ^ e)).tuple 8).prod FiniteOrdinal.bit).index a.1).val := by
  rw [sturmPreprocessKeyAddress_val]
  rcases a with ⟨⟨tag, z⟩, d, t⟩
  rw [productAddress]
  have hd : d.toNat < 2 := by cases d <;> decide
  have ht : t.toNat < 2 := by cases t <;> decide
  let i := (((FiniteOrdinal.fin (2 ^ e)).tuple 8).index tag).val
  change (i * 8 + (4 * z.toNat + 2 * d.toNat + t.toNat)) / 4 = i * 2 + z.toNat
  omega

/-- The address computed for a preprocessing check is the ordinal of that check's projection
site. -/
theorem sturmPreprocessSiteAddress_index {e : ℕ} (a : SturmPreprocessKey e)
    (check : Fin 8) (j : Fin (2 ^ e)) :
    sturmPreprocessSiteAddress e (sturmPreprocessKeyAddress a).val check.val j.val =
      ((sturmProjectionSiteOrdinal (2 ^ e)).index (sturmPreprocessCheckSite a check j)).val := by
  let z : Fin (2 ^ e) := ⟨0, Nat.two_pow_pos e⟩
  let flag := if check.val = 2 then a.2.1 else if check.val = 5 then a.2.2 else false
  let W := FiniteOrdinal.fin (2 ^ e)
  let tags := ((W.tuple 8).prod FiniteOrdinal.bit).index a.1
  let kind : Fin 13 := ⟨sturmPreprocessKind check.val, sturmPreprocessKind_lt check⟩
  have hTwo : ((W.tuple 2).index (fun _ => z)).val = 0 := rfl
  have hThree : ((W.tuple 3).index ![j, z, z]).val = j.val * (2 ^ e) ^ 2 := by
    rw [FiniteOrdinal.tuple_index_succ]
    change j.val * (2 ^ e) ^ 2 + ((W.tuple 2).index (fun _ => z)).val = _
    rw [hTwo, Nat.add_zero]
  have hFlag : sturmPreprocessSiteFlag (sturmPreprocessKeyAddress a).val check.val = flag := by
    unfold sturmPreprocessSiteFlag flag
    rw [sturmPreprocessZero_address]
    by_cases h2 : check.val = 2
    · simp [h2]
    by_cases h5 : check.val = 5
    · simp [h5]
    · simp [h2, h5]
  let A := (W.tuple 8).prod FiniteOrdinal.bit
  let C := (W.tuple 3).prod FiniteOrdinal.bit
  let D := (FiniteOrdinal.fin 13).prod C
  let B := (W.tuple 2).prod D
  change _ = ((A.prod B).index (a.1, fun _ => z, kind, ![j, z, z], flag)).val
  rw [productAddress A B, productAddress (W.tuple 2) D, productAddress (FiniteOrdinal.fin 13) C,
    productAddress (W.tuple 3) FiniteOrdinal.bit, hTwo, hThree,
    sturmPreprocessSiteAddress, boundedTagAddress, hFlag]
  change tags.val * ((2 ^ e) ^ 2 * (13 * ((2 ^ e) ^ 3 * 2))) + kind.val * ((2 ^ e) ^ 3 * 2) +
      j.val * (2 ^ e) ^ 2 * 2 + flag.toNat =
    tags.val * ((2 ^ e) ^ 2 * (13 * ((2 ^ e) ^ 3 * 2))) +
      (0 * (13 * ((2 ^ e) ^ 3 * 2)) + (kind.val * ((2 ^ e) ^ 3 * 2) +
        (j.val * (2 ^ e) ^ 2 * 2 + flag.toNat)))
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_assoc]

end RelativizedClasses
