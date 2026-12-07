import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.DerivativeBank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Semantics
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Prefix

/-! # Pack the one-variable chart tests with the preceding projection state -/

namespace PolynomialSystems

open Polynomial MvPolynomial

/-- The ordinary radix representation in one variable is the corresponding univariate polynomial. -/
theorem radixPolynomial_uniqueAlgEquiv (base : ℕ) (p : MvPolynomial (Fin 1) ℤ) :
    radixPolynomial base p = freeCoordinatePolynomial p := by
  let F : MvPolynomial (Fin 1) ℤ →+* Polynomial ℤ := (uniqueAlgEquiv ℤ (Fin 1)).toRingHom
  suffices radixPolynomial (n := 1) base = F from DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro z
    change (radixPolynomial base) (C z : MvPolynomial (Fin 1) ℤ) =
      (uniqueAlgEquiv ℤ (Fin 1)) (C z)
    simp only [radixPolynomial, eval₂Hom_C, uniqueAlgEquiv_apply, MvPolynomial.eval₂_C]
  · intro i
    have h : i.val = 0 := by have hi := i.isLt; omega
    change (radixPolynomial base) (X i : MvPolynomial (Fin 1) ℤ) =
      (uniqueAlgEquiv ℤ (Fin 1)) (X i)
    simp only [radixPolynomial, eval₂Hom_X', uniqueAlgEquiv_apply, MvPolynomial.eval₂_X, h,
      pow_zero, pow_one]

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- Gather each derivative coefficient prefix and then the carried source registers. -/
def qeFreeChartGather (q tests wire : ℕ) : AddressedGate :=
  let endOfTests := tests * Wd q
  let stride := (parallelDerivativeSchedule q 0).width
  if wire < endOfTests then .copy (wire / Wd q * stride + wire % Wd q)
  else .copy (tests * stride + (wire - endOfTests))

/-- Each derivative prefix is contiguous, with the previous projection frame behind it. -/
abbrev qeFreeChartInputSchedule (source : LayerSchedule) (q m D : ℕ) (base : ℕ → AddressedGate) :
    LayerSchedule :=
  let tests := m * (D + 1)
  let F := qeFreeDerivativeBank source q m D source.width base AddressedGate.copy
  F.routeInto (bitSource (tests * Wd q + source.width)) (qeFreeChartGather q tests)

/-- Compose the parallel derivative circuit directories with the free chart gather. -/
theorem qeFreeChartInputSchedule_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source)
    {q m D : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) (hD : DirectoryNat D)
    {base : List Bool → ℕ → AddressedGate} (hBase : DirectoryRouter (fun x _ j => base x j)) :
    LayerDirectory (fun x => qeFreeChartInputSchedule (source x) (q x) (m x) (D x) (base x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let tests := hm.mul (hD.add (.constant 1))
  let stop := tests.mul W
  let stride := (parallelDerivativeDirectory hq (.constant 0)).width
  let F := qeFreeDerivativeBank_directory (retain := fun _ => AddressedGate.copy)
    hS hq hm hD hS.width hBase (fun _ _ hi => .copy hi)
  apply F.routeInto (LayerDirectory.source (stop.add hS.width))
  intro shape layer wire hf _ hi
  let w := W.comp hf
  let c := stop.comp hf
  let s := stride.comp hf
  exact .branch (hi.lt c) (.copy (((hi.div w).mul s).add (hi.mod w)))
    (.copy (((tests.comp hf).mul s).add (hi.sub c)))

end RelativizedClasses
