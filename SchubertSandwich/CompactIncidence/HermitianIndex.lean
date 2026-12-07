import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! # Ordering of the real coordinates of a Hermitian matrix

The diagonal comes first. Strict lower-triangular entries then appear in row
order, with the real part before the imaginary part. In the square indexing
the imaginary part is stored in the reflected upper entry.
-/

namespace CompactIncidence

/-- The natural index for a square-array coordinate in diagonal-first Hermitian order. -/
def hermitianCoordinateNumber (n i j : ℕ) : ℕ :=
  if i = j then i else
    if j < i then n + i * (i - 1) + 2 * j
    else n + j * (j - 1) + 2 * i + 1

/-- The strict lower row containing the off-diagonal coordinate with the given number. -/
def hermitianCoordinateRow (n k : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => (i + 1) * i ≤ k - n).card

/-- The natural square indices of a diagonal-first Hermitian coordinate. -/
def hermitianCoordinateDecode (n k : ℕ) : ℕ × ℕ :=
  if k < n then (k, k) else
    let i := hermitianCoordinateRow n k
    let t := k - n - i * (i - 1)
    if t % 2 = 0 then (i, t / 2) else (t / 2, i)

private theorem lowerRowEnd (i : ℕ) : i * (i - 1) + 2 * i = (i + 1) * i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [Nat.succ_sub_one]
    ring

private theorem lowerNumber_lt_rowEnd (n i j b : ℕ) (hj : j < i) (hb : b < 2) :
    n + i * (i - 1) + 2 * j + b < n + (i + 1) * i := by
  rw [← lowerRowEnd]
  omega

private theorem lowerNumber_lt {n i j b : ℕ} (hi : i < n) (hj : j < i) (hb : b < 2) :
    n + i * (i - 1) + 2 * j + b < n * n := by
  have hle : (i + 1) * i ≤ n * (n - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he : n + n * (n - 1) = n * n := by
    rw [Nat.mul_sub_one]
    exact Nat.add_sub_of_le (Nat.le_mul_of_pos_right n (by omega))
  calc
    _ < n + (i + 1) * i := lowerNumber_lt_rowEnd n i j b hj hb
    _ ≤ n + n * (n - 1) := Nat.add_le_add_left hle n
    _ = _ := he

/-- Every square entry has an index in the prescribed block of size `n²`. -/
theorem hermitianCoordinateNumber_lt {n i j : ℕ} (hi : i < n) (hj : j < n) :
    hermitianCoordinateNumber n i j < n * n := by
  unfold hermitianCoordinateNumber
  split
  · exact hi.trans_le (Nat.le_mul_of_pos_right n (by omega))
  · rename_i hij
    split
    · simpa only [Nat.add_zero] using lowerNumber_lt (b := 0) hi (by assumption) (by decide)
    · exact lowerNumber_lt hj (by omega) (by decide)

private theorem hermitianCoordinateRow_lower {n i j b : ℕ}
    (hi : i < n) (hj : j < i) (hb : b < 2) :
    hermitianCoordinateRow n (n + i * (i - 1) + 2 * j + b) = i := by
  unfold hermitianCoordinateRow
  have hfilter : (Finset.range n).filter
      (fun s => (s + 1) * s ≤ n + i * (i - 1) + 2 * j + b - n) = Finset.range i := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hs⟩
      by_contra h
      have hmul : (i + 1) * i ≤ (s + 1) * s :=
        Nat.mul_le_mul (by omega) (Nat.le_of_not_gt h)
      have ht := lowerNumber_lt_rowEnd n i j b hj hb
      omega
    · intro hs
      have hmul : (s + 1) * s ≤ i * (i - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact ⟨hs.trans hi, by omega⟩
  rw [hfilter, Finset.card_range]

private theorem hermitianCoordinateDecode_lower {n i j b : ℕ}
    (hi : i < n) (hj : j < i) (hb : b < 2) :
    hermitianCoordinateDecode n (n + i * (i - 1) + 2 * j + b) =
      if b = 0 then (i, j) else (j, i) := by
  unfold hermitianCoordinateDecode
  rw [ite_eq_right (by omega), hermitianCoordinateRow_lower hi hj hb]
  dsimp only
  have ht : n + i * (i - 1) + 2 * j + b - n - i * (i - 1) = 2 * j + b := by omega
  rw [ht]
  have hmod : (2 * j + b) % 2 = b := by omega
  have hdiv : (2 * j + b) / 2 = j := by omega
  rw [hmod, hdiv]

/-- Bounded natural-number decoding recovers the original square indices. -/
theorem hermitianCoordinateDecode_number {n i j : ℕ} (hi : i < n) (hj : j < n) :
    hermitianCoordinateDecode n (hermitianCoordinateNumber n i j) = (i, j) := by
  unfold hermitianCoordinateNumber
  by_cases h : i = j
  · subst j
    simp only [ite_true, hermitianCoordinateDecode, hi]
  · rw [ite_eq_right h]
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      simpa only [Nat.add_zero, ite_true] using
        (hermitianCoordinateDecode_lower (b := 0) hi hji (by decide))
    · rw [ite_eq_right hji]
      simpa only [Nat.one_ne_zero, ite_false] using
        (hermitianCoordinateDecode_lower (b := 1) hj (by omega : i < j) (by decide))

/-- The diagonal-first Hermitian indexing is a bijection. -/
noncomputable def hermitianIndexEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) :=
  Equiv.ofBijective (fun x => ⟨hermitianCoordinateNumber n x.1.val x.2.val,
    hermitianCoordinateNumber_lt x.1.isLt x.2.isLt⟩) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro x y h
    have he : hermitianCoordinateNumber n x.1.val x.2.val =
        hermitianCoordinateNumber n y.1.val y.2.val := congrArg Fin.val h
    have hd := congrArg (hermitianCoordinateDecode n) he
    rw [hermitianCoordinateDecode_number x.1.isLt x.2.isLt,
      hermitianCoordinateDecode_number y.1.isLt y.2.isLt] at hd
    exact Prod.ext (Fin.ext (congrArg Prod.fst hd)) (Fin.ext (congrArg Prod.snd hd)))

/-- The Hermitian order of a square index is the diagonal-first natural number. -/
theorem hermitianIndexEquiv_val {n : ℕ} (i j : Fin n) :
    (hermitianIndexEquiv n (i, j)).val = hermitianCoordinateNumber n i.val j.val :=
  rfl

/-- Inverse Hermitian coordinates are computed by the natural-number decoder. -/
theorem hermitianIndexEquiv_symm_val {n : ℕ} (k : Fin (n * n)) :
    (((hermitianIndexEquiv n).symm k).1.val, ((hermitianIndexEquiv n).symm k).2.val) =
      hermitianCoordinateDecode n k.val := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (hermitianIndexEquiv n).surjective k
  rw [Equiv.symm_apply_apply, hermitianIndexEquiv_val]
  exact (hermitianCoordinateDecode_number i.isLt j.isLt).symm

end CompactIncidence
