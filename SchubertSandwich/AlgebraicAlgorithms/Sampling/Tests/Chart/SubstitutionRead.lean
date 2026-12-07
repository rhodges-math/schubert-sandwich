import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.SubstitutionProducts
import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns

/-! # Exact output of the homogeneous substitution circuit -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The padded circuit reads every coefficient of the chart's homogeneous
substitution, in any fixed modular polynomial representation. -/
theorem chartSubstitutionSchedule_chart {K : Type*} [CommRing K] {q n base degree : ℕ}
    (hb : 1 < base) (hD : degree < base) (hCount : base ^ n ≤ 2 ^ q)
    (hSize : (n + 1) * (degree + 1) + 1 ≤ 2 ^ q)
    (F : Polynomial K →+* (Word q)[X]) (p : MvPolynomial (Fin n) K)
    (u : Option (Fin n) → Polynomial K)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X])
    (row : Fin (2 ^ q))
    (hCoeff : ∀ e : TruncatedExponent (Fin n) degree,
      coefficients row.val (radixExponent base e.val) = F (Polynomial.C (p.coeff e.val)))
    (hCoord : ∀ i : Option (Fin n), coordinate (liftCoordinateEquiv n i).val = F (u i))
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let C := chartSubstitutionSchedule q n base degree
    C.contents (chartSubstitutionInputs coefficients coordinate) C.depth
      (row.val * (densePolynomialSumBank q q).width + bit.val) =
        polynomialPrefixBits (F (chartSignPolynomial p degree u)) bit := by
  classical
  intro C
  rw [chartSubstitutionSchedule_eval n base degree coefficients coordinate row bit,
    chartSignPolynomial_map_sum]
  let E := TruncatedExponent (Fin n) degree
  let e := truncatedExponentAddresses (n := n) hb hD
  let present : E ↪ Fin (2 ^ q) :=
    ⟨fun x => ((e x).val).castLE hCount, fun _ _ h =>
      e.injective (Subtype.ext (Fin.ext (congrArg (fun t : Fin (2 ^ q) => t.val) h)))⟩
  let S := Finset.univ.map present
  let term (t : Fin (2 ^ q)) := ∏ k ∈ Finset.range (2 ^ q),
    chartSubstitutionFactor n base degree coefficients coordinate row.val t.val k
  have hSupport (t : Fin (2 ^ q)) (ht : t ∉ S) :
      ¬(t.val < base ^ n ∧ exponentAddressDegree n base t.val ≤ degree) := by
    intro h
    let s : {j : Fin (base ^ n) // exponentAddressDegree n base j.val ≤ degree} :=
      ⟨⟨t.val, h.1⟩, h.2⟩
    apply ht
    refine Finset.mem_map.mpr ⟨e.symm s, Finset.mem_univ _, Fin.ext ?_⟩
    exact congrArg (fun z => z.val.val) (e.apply_symm_apply s)
  have hSum : (∑ t : Fin (2 ^ q), term t) = ∑ a : E, term (present a) := by
    calc
      _ = ∑ t ∈ S, term t := (Finset.sum_subset (Finset.subset_univ _) (fun t _ ht =>
        chartSubstitutionProduct_inactive (Nat.two_pow_pos _) coefficients coordinate row.val
          (hSupport t ht))).symm
      _ = _ := by
        change (∑ t ∈ Finset.univ.map present, term t) = _
        rw [Finset.sum_map]
  change polynomialPrefixBits (∑ t : Fin (2 ^ q), term t) bit = _
  rw [hSum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let t : Fin (base ^ n) := (e a).val
  have hDegree : exponentAddressDegree n base t.val ≤ degree := (e a).property
  have hE : exponentAtAddress (n := n) base t.val = a.val :=
    congrArg Subtype.val (e.symm_apply_apply a)
  have hAddress : t.val = radixExponent base a.val := rfl
  have h0 : coordinate 0 = F (u none) := hCoord none
  have hi (i : Fin n) : coordinate i.succ.val = F (u (some i)) := hCoord (some i)
  unfold term
  change (∏ k ∈ Finset.range (2 ^ q),
    chartSubstitutionFactor n base degree coefficients coordinate row.val t.val k) = _
  rw [chartSubstitutionProduct_active hSize coefficients coordinate row.val t hDegree]
  rw [hE, hAddress, hCoeff a, h0]
  simp_rw [hi]

end RelativizedClasses
