import SchubertSandwich.RelativizedClasses.CertificateExecution

/-!
# Polynomial time for bounded certificate verification

The setup and verification bounds combine into one natural polynomial. The verifier sees an input
whose length is twice the original length plus the fixed certificate length and the pair delimiter.
-/

namespace RelativizedClasses

open Complexity
open Polynomial

/-- One explicit polynomial for all phases of the bounded certificate machine. -/
noncomputable def certificateTimePolynomial (bound setupTime verifyTime : Polynomial ℕ) :
    Polynomial ℕ :=
  certificateSetupTime setupTime + 4 * bound + 4 * X + 18 +
    verifyTime.comp (2 * X + 2 + bound)

/-- Evaluating the time polynomial gives exactly the composed machine bound. -/
theorem certificateTimePolynomial_eval (bound setupTime verifyTime : Polynomial ℕ) (size : ℕ) :
    (certificateTimePolynomial bound setupTime verifyTime).eval size =
      certificateRunTime bound setupTime verifyTime.eval size := by
  simp only [certificateTimePolynomial, certificateRunTime, certificateVerifyTime,
    TM.pairBuildTime, eval_add, eval_mul, eval_ofNat, eval_X, eval_comp]
  ring

/-- The exact bounded-certificate running time is polynomially bounded in the machine sense. -/
theorem certificateRunTime_bigO (bound setupTime verifyTime : Polynomial ℕ) :
    certificateRunTime bound setupTime verifyTime.eval =O
      (· ^ (certificateTimePolynomial bound setupTime verifyTime).natDegree) :=
  BigO.of_polynomial_bound (certificateTimePolynomial bound setupTime verifyTime)
    (fun size => (certificateTimePolynomial_eval bound setupTime verifyTime size).ge)

end RelativizedClasses
