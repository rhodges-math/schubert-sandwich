import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting
import Mathlib.Algebra.BigOperators.Fin

/-! # Fixed blocks of repeated factors in a padded parallel product -/

namespace RelativizedClasses

variable {R : Type*} [CommMonoid R]

/-- Block i contains the desired number of copies of factor i, followed by units. -/
def rectangularPowerFactor (rows stride : ℕ) (a : ℕ → R) (power : ℕ → ℕ) (j : ℕ) : R :=
  if j < rows * stride ∧ j % stride < power (j / stride) then a (j / stride) else 1

private theorem prod_range_padded_power {a : R} {stride power : ℕ} (h : power ≤ stride) :
    (∏ j ∈ Finset.range stride, if j < power then a else 1) = a ^ power := by
  have ht := Finset.prod_subset (f := fun j => if j < power then a else 1)
    (Finset.range_subset_range.mpr h) (fun j _ hj => ite_eq_right (fun hj' =>
      hj (Finset.mem_range.mpr hj')))
  rw [← ht]
  calc
    _ = ∏ _ ∈ Finset.range power, a := Finset.prod_congr rfl (fun _ hj => ite_eq_left
      (Finset.mem_range.mp hj))
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

/-- A product of rectangularly padded factors is the product of the
prescribed powers, independently of the padding count. -/
theorem rectangularPowerFactor_prod {size rows stride : ℕ} (hsize : rows * stride ≤ size)
    (a : ℕ → R) (power : ℕ → ℕ) (hP : ∀ i < rows, power i ≤ stride) :
    (∏ j ∈ Finset.range size, rectangularPowerFactor rows stride a power j) =
      ∏ i : Fin rows, (a i.val) ^ power i.val := by
  let f := rectangularPowerFactor rows stride a power
  have hSub := Finset.prod_subset (f := f) (Finset.range_subset_range.mpr hsize)
    (fun j _ hj => ite_eq_right (fun hj' => hj (Finset.mem_range.mpr hj'.1)))
  change (∏ j ∈ Finset.range size, f j) = _
  rw [← hSub, ← Fin.prod_univ_eq_prod_range]
  let e : Fin rows × Fin stride ≃ Fin (rows * stride) := finProdFinEquiv
  have hIndex (i : Fin rows) (j : Fin stride) :
      f (e (i, j)).val = if j.val < power i.val then a i.val else 1 := by
    change f (j.val + stride * i.val) = _
    rw [show j.val + stride * i.val = i.val * stride + j.val by ac_rfl]
    unfold f rectangularPowerFactor
    rw [block_address_div i j, block_address_mod i j]
    simp only [block_address_lt i j, true_and]
  rw [← Fintype.prod_equiv e (fun ij => f (e ij).val) (fun j => f j.val) (fun _ => rfl),
    Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp_rw [hIndex]
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < power i.val then a i.val else 1)]
  exact prod_range_padded_power (hP i.val i.isLt)

end RelativizedClasses
