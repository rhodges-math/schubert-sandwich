import SchubertSandwich.Permanents.ValiantDoubleMinor
import SchubertSandwich.Permanents.ValiantXor

/-!
# Cancellation in the two bottom XOR rows

The two signed bottom rows cancel four of their six unordered column pairs. The pairs `(0, 3)`
and `(1, 2)` remain, each with coefficient two, before any external matrix entries are examined.
-/

namespace Permanents

/-- The signed bottom rows of the XOR block leave just its two matched-port minors. -/
theorem permanent_xor_bottomRows {n : ℕ}
    (A : Matrix (Fin (n + 4)) (Fin (n + 4)) ℤ)
    (hzeroFirst : ∀ i : Fin n, A 0 (Fin.castAdd 4 i) = 0)
    (hzeroSecond : ∀ i : Fin n, A 1 (Fin.castAdd 4 i) = 0)
    (hfirst : ∀ port : Fin 4, A 0 (Fin.natAdd n port) = xorPortMatrix 2 port)
    (hsecond : ∀ port : Fin 4, A 1 (Fin.natAdd n port) = xorPortMatrix 3 port) :
    Matrix.permanent A = 2 * (Matrix.permanent (twoRowMinor A 0 2) +
      Matrix.permanent (twoRowMinor A 1 1)) := by
  have h10 := permanent_twoRowMinor_reverse A 1 0 0 0 (by decide) (by decide)
  have h20 := permanent_twoRowMinor_reverse A 2 0 0 1 (by decide) (by decide)
  have h30 := permanent_twoRowMinor_reverse A 3 0 0 2 (by decide) (by decide)
  have h21 := permanent_twoRowMinor_reverse A 2 1 1 1 (by decide) (by decide)
  have h31 := permanent_twoRowMinor_reverse A 3 1 1 2 (by decide) (by decide)
  have h32 := permanent_twoRowMinor_reverse A 3 2 2 2 (by decide) (by decide)
  rw [permanent_expand_two_lastFour A hzeroFirst hzeroSecond]
  simp_rw [hfirst, hsecond]
  simp only [Fin.sum_univ_succ]
  norm_num [xorPortMatrix, Fin.succAbove]
  rw [h10, h20, h30, h21, h31, h32]
  ring

end Permanents
