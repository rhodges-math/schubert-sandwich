import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandArm2
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandRow

/-! # Candidate bank, arm math (part B): the root groups -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

/-- The group root is the corresponding linear-quotient root of the denominator-cleared
components. -/
theorem groupRoot_eq {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hPd : P.natDegree = d) (hP : rec.value = P.map (algebraMap ℚ GaussianRational))
    (hdeg : rec.numerator.natDegree ≤ d) (c e t : ℕ) :
    groupRoot P c e t =
      quotientRootAt ((shiftComp rec d (e - (c + d)) ((c + d) - e) false).map (Int.castRingHom ℚ))
        ((shiftComp rec d (e - (c + d)) ((c + d) - e) true).map (Int.castRingHom ℚ)) (d - 1 - t) :=
  armGroupRoot_eq_of (fun hl hU hV hdeg j => quotientRootAt_C_mul hl hU hV hdeg j) hd hPd
    hP hdeg c e t

end RelativizedClasses
