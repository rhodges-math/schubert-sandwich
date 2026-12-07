import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectoryTuple

/-! # Dense addresses for proposed Sturm preprocessing tags -/

namespace RelativizedClasses

open PolynomialSystems

/-- The two extra flags guess whether the derivative or the test vanishes. -/
abbrev SturmPreprocessKey (e : ℕ) := BoundedTarskiTags (2 ^ e) × Bool × Bool

/-- Use eight degree words of length `e` and three one-bit flags. -/
abbrev sturmPreprocessKeyExponent (e : ℕ) := e * 8 + 3

/-- Enumerate the eight degree fields and three Boolean flags as a product ordinal. -/
def sturmPreprocessKeyOrdinal (e : ℕ) : FiniteOrdinal (SturmPreprocessKey e) :=
  (((FiniteOrdinal.fin (2 ^ e)).tuple 8).prod FiniteOrdinal.bit).prod
    (FiniteOrdinal.bit.prod FiniteOrdinal.bit)

/-- The key space contains exactly two raised to its address exponent many elements. -/
theorem sturmPreprocessKeyOrdinal_size (e : ℕ) :
    (sturmPreprocessKeyOrdinal e).size = 2 ^ sturmPreprocessKeyExponent e := by
  change (2 ^ e) ^ 8 * 2 * (2 * 2) = 2 ^ (e * 8 + 3)
  rw [pow_add (2 : ℕ) (e * 8) 3, pow_mul (2 : ℕ) e 8]
  omega

/-- Decode a valid binary address into its preprocessing key. -/
def sturmPreprocessKeyAt (e : ℕ) (i : Fin (2 ^ sturmPreprocessKeyExponent e)) : SturmPreprocessKey
    e :=
  (sturmPreprocessKeyOrdinal e).index.symm (i.cast (sturmPreprocessKeyOrdinal_size e).symm)

/-- Encode a preprocessing key as the index in the bounded key space. -/
def sturmPreprocessKeyAddress {e : ℕ} (k : SturmPreprocessKey e) : Fin (2 ^
    sturmPreprocessKeyExponent e) :=
  ((sturmPreprocessKeyOrdinal e).index k).cast (sturmPreprocessKeyOrdinal_size e)

/-- Decoding the address of a key recovers that key. -/
@[simp]
theorem sturmPreprocessKeyAt_address {e : ℕ} (k : SturmPreprocessKey e) :
    sturmPreprocessKeyAt e (sturmPreprocessKeyAddress k) = k := by
  unfold sturmPreprocessKeyAt sturmPreprocessKeyAddress
  rw [show (((sturmPreprocessKeyOrdinal e).index k).cast (sturmPreprocessKeyOrdinal_size e)).cast
    (sturmPreprocessKeyOrdinal_size e).symm = (sturmPreprocessKeyOrdinal e).index k from
      Fin.ext rfl]
  exact (sturmPreprocessKeyOrdinal e).index.symm_apply_apply k

/-- Encoding the key at an address recovers the address. -/
@[simp]
theorem sturmPreprocessKeyAddress_at {e : ℕ} (i : Fin (2 ^ sturmPreprocessKeyExponent e)) :
    sturmPreprocessKeyAddress (sturmPreprocessKeyAt e i) = i := by
  unfold sturmPreprocessKeyAt sturmPreprocessKeyAddress
  rw [(sturmPreprocessKeyOrdinal e).index.apply_symm_apply]
  rfl

private theorem productAddress {A B : Type*} (a : FiniteOrdinal A) (b : FiniteOrdinal B)
    (x : A) (y : B) :
    ((a.prod b).index (x, y)).val = (a.index x).val * b.size + (b.index y).val := by
  change (b.index y).val + b.size * (a.index x).val = _
  rw [Nat.mul_comm b.size, Nat.add_comm]

/-- The tuple address times eight is followed by dividend, derivative and test zero bits. -/
theorem sturmPreprocessKeyAddress_val {e : ℕ} (a : SturmPreprocessKey e) :
    (sturmPreprocessKeyAddress a).val =
      (((FiniteOrdinal.fin (2 ^ e)).tuple 8).index a.1.1).val * 8 +
        (4 * a.1.2.toNat + 2 * a.2.1.toNat + a.2.2.toNat) := by
  change ((sturmPreprocessKeyOrdinal e).index a).val = _
  rcases a with ⟨⟨tags, dividendZero⟩, derivativeZero, testZero⟩
  unfold sturmPreprocessKeyOrdinal
  rw [productAddress, productAddress, productAddress]
  change (_ * 2 + dividendZero.toNat) * (2 * 2) + (derivativeZero.toNat * 2 + testZero.toNat) =
    (((FiniteOrdinal.fin (2 ^ e)).tuple 8).index tags).val * 8 +
      (4 * dividendZero.toNat + 2 * derivativeZero.toNat + testZero.toNat)
  omega

/-- The first of the eight degree fields is the highest radix digit. -/
def sturmPreprocessDegree (e key check : ℕ) : ℕ :=
  key / 8 / (2 ^ e) ^ (7 - check) % 2 ^ e

/-- A check at a key's encoded address reads the degree stored in that key for the check. -/
theorem sturmPreprocessDegree_address {e : ℕ} (a : SturmPreprocessKey e) (check : Fin 8) :
    sturmPreprocessDegree e (sturmPreprocessKeyAddress a).val check.val = (a.1.1 check).val := by
  let t := (((FiniteOrdinal.fin (2 ^ e)).tuple 8).index a.1.1).val
  let f := 4 * a.1.2.toNat + 2 * a.2.1.toNat + a.2.2.toNat
  have hf : f < 8 := by
    have hb (b : Bool) : b.toNat < 2 := by cases b <;> decide
    have h₀ := hb a.1.2
    have h₁ := hb a.2.1
    have h₂ := hb a.2.2
    dsimp only [f]
    omega
  have hd : (t * 8 + f) / 8 = t := by omega
  have h := FiniteOrdinal.tuple_index_digit (FiniteOrdinal.fin (2 ^ e)) a.1.1 check
  rw [sturmPreprocessDegree, sturmPreprocessKeyAddress_val, hd]
  change t / (2 ^ e) ^ (8 - (check.val + 1)) % 2 ^ e = (a.1.1 check).val at h
  rwa [show 7 - check.val = 8 - (check.val + 1) by omega]

/-- Sites correspond to root, derivative, first gcd, squarefree, test, second gcd, first and
dividend. -/
def sturmPreprocessKind (check : ℕ) : ℕ :=
  if check = 2 then 3 else if check = 3 then 4 else if check = 4 then 2 else if check
    = 5 then 5 else check

/-- Each of the eight preprocessing checks uses one of the thirteen projection-site kinds. -/
theorem sturmPreprocessKind_lt (check : Fin 8) : sturmPreprocessKind check.val < 13 := by
  unfold sturmPreprocessKind
  have h := check.isLt
  split_ifs <;> omega

/-- The two gcd checks read the matching branch of the second row's vanishing flag. -/
def sturmPreprocessCheckSite {e : ℕ} (a : SturmPreprocessKey e) (check : Fin 8) (j : Fin (2 ^ e)) :
    SturmProjectionSite (2 ^ e) :=
  let zero : Fin (2 ^ e) := ⟨0, Nat.two_pow_pos e⟩
  (a.1, (fun _ => zero), ⟨sturmPreprocessKind check.val, sturmPreprocessKind_lt check⟩,
    ![j, zero, zero], if check.val = 2 then a.2.1 else if check.val = 5 then a.2.2 else false)

end RelativizedClasses
