import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySupport
import Mathlib.Data.Finset.Sort

/-! # Fixed-width enumeration of sparse ternary queries -/

namespace PolynomialSystems

/-- An available slot is either empty or names a coordinate and exponent (one or two). -/
abbrev TernaryQuerySlot (m : ℕ) := Option (Fin m × Bool)

/-- Addresses enumerate padded sparse words in mixed radix, with a padding digit of zero. -/
def sparseTernaryQueryOrdinal (m count : ℕ) : FiniteOrdinal (Fin count → TernaryQuerySlot m) :=
  (FiniteOrdinal.option ((FiniteOrdinal.fin m).prod FiniteOrdinal.bit)).tuple count

/-- The padded sparse query space has `(2 * m + 1)^count` ordinals. -/
theorem sparseTernaryQueryOrdinal_size (m count : ℕ) :
    (sparseTernaryQueryOrdinal m count).size = (2 * m + 1) ^ count := by
  change (m * 2 + 1) ^ count = _
  rw [Nat.mul_comm m 2]

/-- Literal radix digit of the slot. -/
def sparseTernarySlotDigit {m : ℕ} : TernaryQuerySlot m → ℕ
  | none => 0
  | some (i, twice) => 1 + 2 * i.val + twice.toNat

private theorem sparseTernarySlotOrdinal_digit {m : ℕ} (v : TernaryQuerySlot m) :
    ((FiniteOrdinal.option ((FiniteOrdinal.fin m).prod FiniteOrdinal.bit)).index v).val =
      sparseTernarySlotDigit v := by
  rcases v with _ | ⟨i, twice⟩
  · rfl
  · change twice.toNat + 2 * i.val + 1 = 1 + 2 * i.val + twice.toNat
    omega

/-- The ordinal of a sparse query is the base-`2 * m + 1` number given by its slot digits. -/
theorem sparseTernaryQueryOrdinal_val {m count : ℕ} (word : Fin count → TernaryQuerySlot m) :
    ((sparseTernaryQueryOrdinal m count).index word).val =
      ∑ i, sparseTernarySlotDigit (word i) * (2 * m + 1) ^ (count - 1 - i.val) := by
  induction count with
  | zero =>
    change 0 = _
    simp
  | succ count ih =>
    let tail : Fin count → TernaryQuerySlot m := fun i => word i.succ
    change ((sparseTernaryQueryOrdinal m count).index tail).val + (m * 2 + 1) ^ count *
      ((FiniteOrdinal.option ((FiniteOrdinal.fin m).prod FiniteOrdinal.bit)).index (word 0)).val = _
    rw [ih tail, sparseTernarySlotOrdinal_digit, Nat.mul_comm m 2]
    simp [Fin.sum_univ_succ, tail, Nat.add_comm, Nat.mul_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [show count - 1 - i.val = count - (i.val + 1) by omega]

/-- In the canonical word, occupied columns occur in increasing order before the padding. -/
def sparseTernaryPadded {m : ℕ} (count : ℕ) (e : Fin m → Fin 3) :
    List (TernaryQuerySlot m) :=
  ((ternaryQuerySupport e).sort.map fun i => some (i, decide (e i = 2))) ++
    List.replicate (count - (ternaryQuerySupport e).card) none

/-- If the support fits the budget, the padded query has exactly the allocated number of slots. -/
theorem sparseTernaryPadded_length {m count : ℕ} {e : Fin m → Fin 3}
    (h : (ternaryQuerySupport e).card ≤ count) : (sparseTernaryPadded count e).length = count := by
  simp only [sparseTernaryPadded, List.length_append, List.length_map, Finset.length_sort,
    List.length_replicate, Nat.add_sub_of_le h]

/-- A coordinate appears exactly when its exponent is nonzero, and its Boolean flag identifies
exponent two. -/
theorem sparseTernaryPadded_mem {m count : ℕ} (e : Fin m → Fin 3)
    (i : Fin m) (flag : Bool) :
    some (i, flag) ∈ sparseTernaryPadded count e ↔ e i ≠ 0 ∧ decide (e i = 2) = flag := by
  simp only [sparseTernaryPadded, List.mem_append, List.mem_replicate, Option.some_ne_none,
    and_false, or_false, List.mem_map, Option.some.injEq, Prod.mk.injEq, Finset.mem_sort,
    ternaryQuerySupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl, hf⟩
    exact ⟨hj, hf⟩
  · rintro ⟨hi, hf⟩
    exact ⟨i, hi, rfl, hf⟩

/-- Encode a monomial by its increasing support, left aligned in the address word. -/
def sparseTernaryQueryEncode {m count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) : Fin count → TernaryQuerySlot m :=
  fun j => (sparseTernaryPadded count e).get (j.cast (sparseTernaryPadded_length h).symm)

/-- Reading the finite query encoding in order gives the padded list of its slots. -/
theorem ofFn_sparseTernaryQueryEncode {m count : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ count) :
    List.ofFn (sparseTernaryQueryEncode e h) = sparseTernaryPadded count e := by
  apply List.ext_getElem (by simpa using (sparseTernaryPadded_length h).symm)
  intro j hj _
  simp only [List.getElem_ofFn, sparseTernaryQueryEncode, List.get_eq_getElem, Fin.val_cast]

/-- Every slot supplies a factor of degree at most twice the degree of its chosen input. -/
def sparseTernarySlotFactor {M : Type*} [Monoid M] {m : ℕ}
    (input : Fin m → M) : TernaryQuerySlot m → M
  | none => 1
  | some (i, twice) => input i ^ (if twice then (2 : ℕ) else 1)

/-- An addressed product can be evaluated with only the number of factors named by the address. -/
def sparseTernaryQueryProduct {M : Type*} [CommMonoid M] {m count : ℕ}
    (input : Fin m → M) (word : Fin count → TernaryQuerySlot m) : M :=
  ∏ j, sparseTernarySlotFactor input (word j)

private theorem sparseTernaryPadded_factors {M : Type*} [CommMonoid M] {m count : ℕ}
    (input : Fin m → M) (e : Fin m → Fin 3) :
    ((sparseTernaryPadded count e).map (sparseTernarySlotFactor input)).prod =
      ∏ i, input i ^ (e i).val := by
  simp only [sparseTernaryPadded, List.map_append, List.prod_append, List.map_replicate,
    sparseTernarySlotFactor, List.prod_replicate, one_pow, mul_one, List.map_map]
  have hmap : (ternaryQuerySupport e).sort.map
      (fun i => input i ^ (if decide (e i = 2) then (2 : ℕ) else 1)) =
      (ternaryQuerySupport e).sort.map (fun i => input i ^ (e i).val) := by
    apply List.map_congr_left
    intro i hi
    have hn : e i ≠ 0 := by simpa [ternaryQuerySupport] using hi
    congr 1
    by_cases h₂ : e i = 2
    · simp [h₂]
    · have hne₀ : (e i).val ≠ 0 := fun he => hn (Fin.ext he)
      have hne₂ : (e i).val ≠ 2 := fun he => h₂ (Fin.ext he)
      have hlt : (e i).val < 3 := (e i).isLt
      simpa [h₂] using (show 1 = (e i).val by omega)
  change ((ternaryQuerySupport e).sort.map
    (fun i => input i ^ (if decide (e i = 2) then (2 : ℕ) else 1))).prod = _
  rw [hmap, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have h0 : e i = 0 := by simpa [ternaryQuerySupport] using hi
  simp [h0]

/-- For a supported ternary exponent vector, the selected factors multiply to the full product with
those exponents. -/
theorem sparseTernaryQueryProduct_encode {M : Type*} [CommMonoid M] {m count : ℕ}
    (input : Fin m → M) (e : Fin m → Fin 3) (h : (ternaryQuerySupport e).card ≤ count) :
    sparseTernaryQueryProduct input (sparseTernaryQueryEncode e h) = ∏ i, input i ^ (e i).val := by
  rw [sparseTernaryQueryProduct, ← List.prod_ofFn]
  change (List.ofFn (sparseTernarySlotFactor input ∘ sparseTernaryQueryEncode e h)).prod = _
  rw [← List.map_ofFn, ofFn_sparseTernaryQueryEncode]
  exact sparseTernaryPadded_factors input e

end PolynomialSystems
