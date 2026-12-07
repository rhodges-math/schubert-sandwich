import SchubertSandwich.RealAlgebraicSets.Elimination.FeasibilityDeformation
import SchubertSandwich.PolynomialSystems.Elimination.DeformedStationarityLine
import Mathlib.Data.Fintype.Pigeonhole

/-! # A single active constraint set along a sequence of local minima -/

namespace PolynomialSystems

open MvPolynomial Set Filter Topology
open scoped Classical

variable {ι : Type*} {n : ℕ}

/-- An active constraint set of size at most the ambient dimension. -/
abbrev ActiveConstraintSet (S : Finset ι) (n : ℕ) :=
  {D // D ∈ S.powerset ∧ D.card ≤ n}

/-- There are finitely many bounded active subsets of a finite constraint set. -/
instance (S : Finset ι) (n : ℕ) : Finite (ActiveConstraintSet S n) :=
  Finite.of_injective (fun D : ActiveConstraintSet S n => (⟨D.val, D.property.1⟩ : S.powerset))
    (fun _ _ h => Subtype.ext (congrArg (fun z : S.powerset => z.val) h))

private theorem exists_constant_subsequence {α : Type*} [Finite α] (u : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, u (φ k) = a := by
  obtain ⟨a, h⟩ := Finite.exists_infinite_fiber u
  have hInf : (u ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp h
  obtain ⟨φ, hφ, he⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => u n = a) (fun N => by
      obtain ⟨n, hn, hlt⟩ := hInf.exists_gt N
      exact ⟨n, hlt, hn⟩)
  exact ⟨a, φ, hφ, he⟩

/-- Every initial component is met by a limit of zeros of one stationarity
pencil, with the active set fixed along a subsequence of positive parameters. -/
theorem exists_activeSet_limit_of_component (g : ι → MvPolynomial (Fin n) ℝ)
    (a : ι → ℝ) (d : ℕ) (hd : Even d) (ha : ∀ i, 0 ≤ a i) (S : Finset ι)
    (t : ℕ → ℝ) (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1)
    (htAnti : Antitone t) (ht : Tendsto t atTop (𝓝 0))
    (hCard : ∀ k (x : Fin n → ℝ),
      (S.filter fun i => aeval x (deformedConstraint g a d (t k) i) = 0).card ≤ n)
    (f : MvPolynomial (Fin n) ℝ) (hcompact : ∀ b : ℝ, IsCompact {x | aeval x f ≤ b})
    {x : Fin n → ℝ} (hx : x ∈ polynomialFeasibleSet g S) :
    ∃ y ∈ connectedComponentIn (polynomialFeasibleSet g S) x,
      ∃ (D : ActiveConstraintSet S n) (u : ℕ → Fin n → ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto u atTop (𝓝 y) ∧
        ∀ k, aeval (u k) (specializePolynomial (t (φ k)) (deformedStationarityLine f g a d D.val))
          = 0 := by
  obtain ⟨y, hy, u, φ, hφ, hulim, hMin⟩ :=
    exists_deformation_limit_of_localMinima g a d hd ha S t ht0 ht1 htAnti ht f hcompact hx
  let D := fun k : ℕ => S.filter (fun i => aeval (u k) (deformedConstraint g a d (t (φ k)) i) = 0)
  let D' : ℕ → ActiveConstraintSet S n := fun k =>
    ⟨D k, Finset.mem_powerset.mpr (Finset.filter_subset _ _), hCard (φ k) (u k)⟩
  obtain ⟨A, ψ, hψ, hA⟩ := exists_constant_subsequence D'
  refine ⟨y, hy, A, u ∘ ψ, φ ∘ ψ, hφ.comp hψ, hulim.comp hψ.tendsto_atTop, fun k => ?_⟩
  let U := deformedConstraint g a d (t (φ (ψ k)))
  have hD : D (ψ k) = A.val := congrArg Subtype.val (hA k)
  change aeval (u (ψ k)) (specializePolynomial (t (φ (ψ k)))
    (deformedStationarityLine f g a d A.val)) = 0
  rw [specializePoly_stationarityLine, ← hD]
  change aeval (u (ψ k)) (stationarityPolynomial f U (D (ψ k))) = 0
  exact stationarityPoly_zero_of_localMin f U S _ (hMin (ψ k)).1 (hMin (ψ k)).2

end PolynomialSystems
