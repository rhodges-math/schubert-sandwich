import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.SturmSource

/-! # Read the original parameter and test coefficient columns -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

private abbrev W (q : ℕ) := 2 ^ q * 2 ^ q

/-- Read one coefficient in the parameter variable, retaining its whole base polynomial. -/
def originalChartCoefficient (source : LayerSchedule) (q base vars offset degree : ℕ)
    : LayerSchedule :=
  source.routeInto (bitSource (W q)) (sturmUnflattenGate q base vars offset degree)

/-- Extracting a coefficient from a packed chart polynomial has a polynomial-time schedule
directory. -/
theorem originalChartCoefficient_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source) {q base vars offset degree : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat base) (hv : UnaryFn vars)
    (ho : DirectoryNat offset) (hd : DirectoryNat degree) :
    LayerDirectory (fun x => originalChartCoefficient (source x) (q x) (base x) (vars x)
      (offset x) (degree x)) := by
  let N := DirectoryNat.twoPow hq
  apply hS.routeInto (LayerDirectory.source (N.mul N))
  intro shape layer wire hf _ hi
  exact sturmUnflattenGate_directory (hq.comp hf) (hb.comp hf) (hv.comp hf) (ho.comp hf)
    (hd.comp hf) hi

/-- The coefficient extractor returns the exact radix-encoded prefix of the requested chart
root-test coefficient. -/
theorem originalChartCoefficient_prefix {source : LayerSchedule} {q m n b d base : ℕ}
    (hBase : 1 < base) (hRoom : base ^ (b + 1) ≤ 2 ^ q)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (test : SamplingRootTest m n d)
    (hDegree : (flattenUnivariate b (samplingRootTestPolynomial g s test)).totalDegree < base)
    (input : Fin source.literalCount → Bool)
    (hRead : ∀ bit : Fin (W q), source.contents input source.depth (samplingThomTargetAddress
      q test bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
        test)) bit)
    (degree : ℕ) (bit : Fin (W q)) :
    let S := originalChartCoefficient source q base b (samplingThomTargetAddress q test 0) degree
    S.contents input S.depth bit.val = polynomialPrefixBits
      (radixWordPolynomial base ((samplingRootTestPolynomial g s test).coeff degree)) bit := by
  intro S
  let offset := samplingThomTargetAddress q test 0
  let p := samplingRootTestPolynomial g s test
  let u := bitSource (W q)
  let gate := sturmUnflattenGate q base b offset degree
  have h := congrFun (LayerSchedule.routeInto_contents source u gate input) bit.val
  change S.contents input S.depth bit.val = _ at h
  rw [h, bitSource_contents]
  obtain ⟨hd, hc⟩ := flattenUnivariate_degree_bounds p
  refine sturmUnflattenGate_read hBase hRoom p hDegree (hd.trans_lt hDegree)
    (fun j => (hc j).trans_lt hDegree) _ (fun j => ?_) degree bit
  have hj : offset + j.val = samplingThomTargetAddress q test j.val := by
    cases test <;> simp only [offset, samplingThomTargetAddress, Nat.add_zero, Nat.add_assoc]
  rw [hj]
  exact hRead j

end RelativizedClasses
