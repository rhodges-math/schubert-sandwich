import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Multiplicity

/-! # A compact common register bound for all multiplicity layer arms -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

/-- A single bound suffices for all stages of a valid multiplicity request. -/
theorem integerMultiplicityLayer_eval {q size degree k bits : ℕ}
    (hcap : integerMultiplicityCapacity size degree bits < 2 ^ q)
    (hs : degree + degree ≤ size) (hs' : degree + 1 ≤ size)
    {p : ℤ[X]} (hp : p ≠ 0) (hd : p.natDegree = degree) (hk : k ≤ degree)
    (hcoeff : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ bits) (i : Fin (2 ^ q * 2 ^ q)) :
    (integerMultiplicityLayerSchedule q size degree k (integerMultiplicityScaleBits size degree
      bits)).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (ZMod (2 ^ (2 ^ q)))))) i =
      polynomialPrefixBits ((integralDerivativeLayer p k).map (Int.castRingHom (ZMod (2 ^
        (2 ^ q))))) i := by
  unfold integerMultiplicityCapacity at hcap
  dsimp only at hcap
  have hq : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    rw [hz, pow_zero] at hcap
    omega
  exact integerMultiplicityLayerSchedule_eval (q := q) (size := size) (degree := degree) (k := k)
    (bits := bits) (width := integerMultiplicityScaleBits size degree bits)
    hq (by omega) hs hs' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) hp hd hk hcoeff i

end RelativizedClasses
