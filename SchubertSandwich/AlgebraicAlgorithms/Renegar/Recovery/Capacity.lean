import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Extend
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Output

/-! # Balanced subtree signs agree with one contiguous chart interval -/

namespace PolynomialSystems

/-- Concatenating adjacent local sign slices gives the sign slice on their combined interval. -/
theorem recoveryLocalSign_append {m k l : ℕ} (s : Fin m → SignType) (first : ℕ) :
    ternaryQueryAppend (recoveryLocalSign (k := k) first s) (recoveryLocalSign (k := l)
      (first + k) s) =
      recoveryLocalSign (k := k + l) first s := by
  funext j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k + l)).surjective j
  rcases i with a | b
  · simp [ternaryQueryAppend, recoveryLocalSign]
    rfl
  · simp [ternaryQueryAppend, recoveryLocalSign, Nat.add_assoc]
    rfl

/-- At every original coordinate, a padded local sign vector starting at zero has the original
sign. -/
theorem recoveryLocalSign_castLE {m k : ℕ} (s : Fin m → SignType) (h : m ≤ k) (j : Fin m) :
    recoveryLocalSign (k := k) 0 s (j.castLE h) = s j := by
  simp only [recoveryLocalSign, Nat.zero_add, Fin.val_castLE, dite_eq_left j.isLt]

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- All stored lanes at or beyond the test count are discarded at the final chart output. -/
theorem recoveryLeafDepth_reaches (tests : ℕ) : tests ≤ 2 ^ tests.size :=
  (Nat.size_le.mp le_rfl).le

/-- Choose the signed circuit exponent from the explicit maximum integer word budget. -/
def recoveryWordExponent (slots bound : ℕ) : ℕ :=
  (max (slots * slots + 1)
    (max ((slots * slots + bound) * (slots * slots) + 1)
      ((slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1))).size

/-- The selected word exponent fits the square row capacity, Cramer coefficient bound and Gram
bound. -/
theorem recoveryWordExponent_fits (slots bound : ℕ) :
    slots * slots + 1 ≤ 2 ^ recoveryWordExponent slots bound ∧
    (slots * slots + bound) * (slots * slots) + 1 < 2 ^ recoveryWordExponent slots bound ∧
    (slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1 < 2 ^ recoveryWordExponent
      slots bound := by
  unfold recoveryWordExponent
  have h := Nat.size_le.mp (le_rfl : (max (slots * slots + 1)
    (max ((slots * slots + bound) * (slots * slots) + 1)
      ((slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1))).size ≤ _)
  exact ⟨(le_max_left _ _).trans h.le, (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt h),
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt h)⟩

/-- The recovery word exponent is computable in unary from the compact slot count and weight
bound. -/
theorem recoveryWordExponent_unary {slots bound : List Bool → ℕ}
    (hs : DirectoryNat slots) (hb : DirectoryNat bound) :
    UnaryFn (fun x => recoveryWordExponent (slots x) (bound x)) := by
  let one := DirectoryNat.constant 1
  let z := DirectoryNat.constant (2 * 0)
  let sq := hs.mul hs
  let signed := ((sq.add hb).mul sq).add one
  let gram := (((sq.add (sq.add z)).add one).mul sq).add one
  exact ((sq.add one).max (signed.max gram)).size_unary

end RelativizedClasses
