import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Layout
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelBlocks

/-! # Unpacking one addressed gradient equation coefficient -/

namespace RelativizedClasses

/-- The parameter coefficient has the linear-form prefix, two deformation digits,
and the base-index suffix. -/
def outerPencilParameter (n base linear outer inner rest : ℕ) : ℕ :=
  linear + base ^ (n + 1) * (outer + base * (inner + base * rest))

/-- Decoding a canonical pencil address returns its shifted derivative and parameter indices. -/
theorem outerPencilAddress_at {q n base : ℕ} (hb : 1 < base)
    (j : Fin n) (spatial : Fin (base ^ n)) (linear outer inner rest : ℕ)
    (hLin : linear < base ^ (n + 1)) (ho : outer < base) (hi : inner < base)
    (hCap : outerPencilParameter n base linear outer inner rest < 2 ^ q) :
    let shift := base ^ j.val
    let digit := spatial.val / shift % base + 1
    let moved := spatial.val + shift
    let previous := inner + base * (moved + base ^ n * rest)
    let position := (j.val * base ^ n + spatial.val) * 2 ^ q +
      outerPencilParameter n base linear outer inner rest
    outerPencilAddress q n base position =
      { equation := j.val, outer, inner, shiftedSpatial := moved, degreeFactor := digit,
        priorIndex := previous,
        active := decide (linear = 0 ∧ outer < 2 ∧ digit < base ∧ previous < 2 ^ q) } := by
  intro shift digit moved previous position
  let f : Fin (n * base ^ n) := ⟨j.val * base ^ n + spatial.val, block_address_lt j spatial⟩
  let p : Fin (2 ^ q) := ⟨outerPencilParameter n base linear outer inner rest, hCap⟩
  have h₀ : position / 2 ^ q = f.val := block_address_div f p
  have h₁ : position % 2 ^ q = p.val := block_address_mod f p
  have h₂ : f.val / base ^ n = j.val := block_address_div j spatial
  have h₃ : f.val % base ^ n = spatial.val := block_address_mod j spatial
  have hP : 0 < base ^ (n + 1) := Nat.pow_pos (by omega)
  have hB : 0 < base := by omega
  have hLow : p.val % base ^ (n + 1) = linear := by
    change (outerPencilParameter n base linear outer inner rest) % base ^ (n + 1) = _
    rw [outerPencilParameter, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLin]
  have hRest : p.val / base ^ (n + 1) = outer + base * (inner + base * rest) := by
    change (outerPencilParameter n base linear outer inner rest) / base ^ (n + 1) = _
    rw [outerPencilParameter, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hLin, zero_add]
  have hTail : (outer + base * (inner + base * rest)) / base = inner + base * rest := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ho, zero_add]
  have hEnd : (inner + base * rest) / base = rest := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hi, zero_add]
  simp only [outerPencilAddress, h₀, h₁, h₂, h₃, hLow, hRest, hTail, hEnd,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hi,
    min_eq_right j.isLt.le, j.isLt, true_and]
  rfl

end RelativizedClasses
