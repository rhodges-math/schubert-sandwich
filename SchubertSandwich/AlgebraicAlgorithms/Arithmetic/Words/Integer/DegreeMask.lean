import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDegreeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero

/-! # Detect the integer degree from exact coefficient words -/

namespace RelativizedClasses

open Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The leading coefficient keeps its degree when it fits the signed word. -/
theorem natDegree_map_word_eq {q : ℕ} {p : ℤ[X]} (hp : p ≠ 0)
    (hfit : signedWordFits (2 ^ q) p.leadingCoeff) :
    (p.map (Int.castRingHom (Word q))).natDegree = p.natDegree := by
  let P := p.map (Int.castRingHom (Word q))
  have hcoeff : P.coeff p.natDegree ≠ 0 := by
    rw [coeff_map, coeff_natDegree, Int.coe_castRingHom]
    exact (not_congr (intCast_word_eq_zero (Nat.two_pow_pos q) hfit)).mpr (leadingCoeff_ne_zero.mpr
      hp)
  exact le_antisymm natDegree_map_le (le_natDegree_of_ne_zero hcoeff)

/-- A signed coefficient stream selects the original leading degree. -/
theorem parallelIntegerDegreeMask_eval {q : ℕ} {p : ℤ[X]} (hp : p ≠ 0)
    (hfit : signedWordFits (2 ^ q) p.leadingCoeff) (bound : p.natDegree < 2 ^ q)
    (i : Fin (2 ^ q)) :
    (parallelDegreeMask q).circuit.eval (polynomialPrefixBits (p.map (Int.castRingHom
      (Word q)))) i =
      decide (i.val = p.natDegree) := by
  let P := p.map (Int.castRingHom (Word q))
  have hd := natDegree_map_word_eq hp hfit
  have hP : P ≠ 0 := by
    intro h0
    have hs := congrArg (fun f : (Word q)[X] => f.coeff p.natDegree) h0
    simp only [P, coeff_map, coeff_natDegree, Int.coe_castRingHom, coeff_zero] at hs
    exact (leadingCoeff_ne_zero.mpr hp) ((intCast_word_eq_zero (Nat.two_pow_pos q) hfit).mp hs)
  have hbound : P.natDegree < 2 ^ q := hd.symm ▸ bound
  rw [parallelDegreeMask_eval P hP hbound, hd]

end RelativizedClasses
