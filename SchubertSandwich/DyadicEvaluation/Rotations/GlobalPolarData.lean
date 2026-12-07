import SchubertSandwich.DyadicEvaluation.Rotations.PolarFP
import SchubertSandwich.DyadicEvaluation.Rotations.SparseJets

/-!
# Polar numerator arrays in global coordinate directions

The two local derivative coordinates of a polar block select its radial and angular positions
inside a larger coordinate space. All other first and second derivative entries are zero.
-/

namespace DyadicEvaluation

open RationalRotations Complexity LinearProgramming

/-- Select the radial or angular local direction of a global natural coordinate. -/
def polarDirectionLookup (radial angular i : ℕ) : Option (Fin 2) :=
  if i = radial then some 0 else if i = angular then some 1 else none

/-- A common integer magnitude bound survives sparse coordinate reindexing. -/
theorem JetAbsBound.sparse {ι κ : Type*} (lookup : ι → Option κ)
    {a : SecondJet κ ℤ} {M : ℤ} (ha : JetAbsBound a M) :
    JetAbsBound (sparseJet lookup a) M := by
  apply JetAbsBound.of_cast
  rw [sparseJet_map (Int.castRingHom ℝ) (map_zero _) lookup a]
  exact sparseJet_bound lookup ha.cast

/-- A rational polar entry jet in global natural coordinate directions. -/
def globalPolarJet (imag : Bool) (r θ : ℚ) (a radial angular : ℕ) (i j : Fin 2) :
    SecondJet ℕ ℚ :=
  sparseJet (polarDirectionLookup radial angular)
    (if imag then polarImJet r θ a i j else polarReJet r θ a i j)

/-- Common-denominator polar integer numerators in global natural coordinate directions. -/
def globalPolarNumeratorJet (imag : Bool) (p : ℤ) (t : ℕ) (pθ : ℤ)
    (tθ a radial angular : ℕ) (i j : Fin 2) : SecondJet ℕ ℤ :=
  sparseJet (polarDirectionLookup radial angular) (polarNumeratorJet imag p t pθ tθ a i j)

/-- Sparse global numerator arrays divided by the common denominator give the rational jets. -/
theorem globalPolarNumeratorJet_div_denominator (imag : Bool) (p pθ : ℤ) {t tθ : ℕ}
    (ht : 0 < t) (htθ : 0 < tθ) (a radial angular : ℕ) (i j : Fin 2) :
    (globalPolarNumeratorJet imag p t pθ tθ a radial angular i j).map
      (fun n : ℤ => (n : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        globalPolarJet imag ((p : ℚ) / t) ((pθ : ℚ) / tθ) a radial angular i j := by
  rw [globalPolarNumeratorJet, sparseJet_map _ (by simp) _ _,
    polarNumeratorJet_div_denominator imag p pθ ht htθ a i j]
  rfl

/-- Sparse global numerator arrays retain the local polynomial integer magnitude budget. -/
theorem globalPolarNumeratorJet_abs_bound (imag : Bool) {p pθ : ℤ} {t tθ L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hpθ : |pθ| ≤ (2 : ℤ) ^ L) (htθ : tθ ≤ 2 ^ L)
    (a radial angular : ℕ) (i j : Fin 2) :
    JetAbsBound (globalPolarNumeratorJet imag p t pθ tθ a radial angular i j)
      ((2 : ℤ) ^ polarBitBudget a L) :=
  (polarNumeratorJet_abs_bound imag hp ht hpθ htθ a i j).sparse _

/-- The local component values remain polynomial-time at every sufficiently large common width. -/
theorem globalPolarNumeratorJet_wordFn (imag : Bool) {A T Tθ W R S : List Bool → ℕ}
    {P Pθ : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W)
    (hp : WordFn W P) (ht : WordFn W fun z => (T z : ℤ))
    (hpθ : WordFn W Pθ) (htθ : WordFn W fun z => (Tθ z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 25) ≤ W z) (i j : Fin 2) :
    WordFn W fun z => (globalPolarNumeratorJet imag (P z) (T z) (Pθ z) (Tθ z)
      (A z) (R z) (S z) i j).value :=
  (polarNumeratorJet_wordFn imag hA hW hp ht hpθ htθ hwidth i j).1

end DyadicEvaluation
