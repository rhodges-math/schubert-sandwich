import SchubertSandwich.RealAlgebraicSets.QuadraticSublevel
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A uniform bound on components of real algebraic sets

The sum of squares of the defining equations vanishes exactly on the
algebraic set. A finite sample of its components can be captured in
bounded quadratic sublevels without identifying any of the sampled
components in the limit.
-/

namespace RealAlgebraicSets

open MvPolynomial PolynomialSystems Set Filter
open scoped Topology Classical

variable {σ ι : Type*} [Fintype ι]

/-- The common real zero set of a family of multivariate polynomials. -/
def zeroSet (p : ι → MvPolynomial σ ℝ) : Set (σ → ℝ) := {x | ∀ j, aeval x (p j) = 0}

private noncomputable def sumSquares (p : ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ j, p j ^ 2

private theorem aeval_sumSquares (p : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    aeval x (sumSquares p) = ∑ j, aeval x (p j) ^ 2 := by simp [sumSquares]

private theorem aeval_sumSquares_eq_zero_iff (p : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    aeval x (sumSquares p) = 0 ↔ x ∈ zeroSet p := by
  rw [aeval_sumSquares, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [zeroSet, pow_eq_zero_iff]

private theorem sumSquares_degree_le {p : ι → MvPolynomial σ ℝ} {k : ℕ}
    (hp : ∀ j, (p j).totalDegree ≤ k) : (sumSquares p).totalDegree ≤ 2 * k := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_pow (p i) 2).trans (Nat.mul_le_mul_left _ (hp i))

variable [Fintype σ]

private theorem sample_zeroSet_card_le [Nonempty σ] {p : ι → MvPolynomial σ ℝ} {k : ℕ}
    (hk : 0 < k) (hp : ∀ j, (p j).totalDegree ≤ k) {ι' : Type*} [Finite ι']
    (x : ι' → zeroSet p) (hsep : Function.Injective (ConnectedComponents.mk ∘ x)) :
    Nat.card ι' ≤ k * (2 * k - 1) ^ (Fintype.card σ - 1) := by
  let y : ι' → (σ → ℝ) := Subtype.val ∘ x
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : σ → ℝ)).mp
    (finite_range y).isCompact.isBounded
  let R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hy (j : ι') : ‖y j‖ ≤ R := by
    have h := hR₀ (mem_range_self j)
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  have hi : σ := Classical.choice inferInstance
  let f := sumSquares p
  have hfn (x : σ → ℝ) : 0 ≤ aeval x f := by
    rw [aeval_sumSquares]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let δ := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hex (n : ℕ) := exists_compact_quadratic_approximation f hfn hi
    (sumSquares_degree_le hp) hk (hδ n) hR
  choose T hTB hTf hTs hTc using hex
  let K := (quadraticApproximationBounds σ R).1
  let L := (quadraticApproximationBounds σ R).2
  have hlim : (⋂ n, closure (⋃ m ≥ n, T m)) ⊆ zeroSet p := by
    intro w hw
    apply (aeval_sumSquares_eq_zero_iff p w).mp
    change aeval w f = 0
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hfn w)
    have hconv : Tendsto (fun n => δ n * L) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const L
    have hsmall : ∀ᶠ n in atTop, δ n * L < aeval w f / 2 :=
      hconv (Iio_mem_nhds (half_pos hpos))
    obtain ⟨n, hn⟩ := eventually_atTop.mp hsmall
    have hcl : IsClosed {v : σ → ℝ | aeval v f ≤ aeval w f / 2} :=
      isClosed_le (continuous_iff_continuousAt.mpr fun v =>
        (aeval_hasStrictFDerivAt f v).hasFDerivAt.continuousAt) continuous_const
    have hsub : (⋃ m ≥ n, T m) ⊆ {v | aeval v f ≤ aeval w f / 2} := by
      rintro v hv
      obtain ⟨m, hv⟩ := mem_iUnion.mp hv
      obtain ⟨hm, hvm⟩ := mem_iUnion.mp hv
      exact le_trans (hTf m v hvm) (hn m hm).le
    have hbad : aeval w f ≤ aeval w f / 2 := closure_minimal hsub hcl (mem_iInter.mp hw n)
    linarith
  refine sample_card_le_of_compact_approximations (B := Metric.closedBall 0 K)
    (isCompact_closedBall _ _) hTB hlim y ?_ ?_ hTc
  · intro a b hab h
    have ha : y a ∈ zeroSet p := (x a).property
    rw [connectedComponentIn_eq_image ha] at h
    obtain ⟨u, hu, heq⟩ := h
    have hu' : u = x b := Subtype.ext heq
    have hquot := ConnectedComponents.coe_eq_coe'.mpr hu
    have ha' : (⟨y a, ha⟩ : zeroSet p) = x a := Subtype.ext rfl
    exact hab (hsep (by simpa only [Function.comp_apply, hu', ha'] using hquot.symm))
  · exact fun n j => hTs n (y j) (hy j) ((aeval_sumSquares_eq_zero_iff p _).mpr (x j).property)

/-- A degree bound for equations in a finite number of real coordinates bounds the
number of connected components of their common zero set. -/
theorem componentCount_le_milnor (p : ι → MvPolynomial σ ℝ) {k : ℕ}
    (hk : 0 < k) (hp : ∀ j, (p j).totalDegree ≤ k) :
    ENat.card (ConnectedComponents (zeroSet p)) ≤
      (↑(k * (2 * k - 1) ^ (Fintype.card σ - 1)) : ℕ∞) := by
  classical
  cases isEmpty_or_nonempty σ with
  | inl h =>
    have : Subsingleton (zeroSet p) := inferInstance
    have := ConnectedComponents.surjective_coe.subsingleton (α := zeroSet p)
    have hone := ENat.card_le_card_of_injective (f := fun _ : ConnectedComponents (zeroSet p) => ())
      (fun _ _ _ => Subsingleton.elim _ _)
    have hk' : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
    have hb : ENat.card (ConnectedComponents (zeroSet p)) ≤ (k : ℕ∞) :=
      hone.trans (by simpa using hk')
    simpa using hb
  | inr h =>
    let c := k * (2 * k - 1) ^ (Fintype.card σ - 1)
    refine enatCard_le_of_no_embedding _ c ?_
    rintro ⟨e⟩
    have hs (j : Fin (c + 1)) : ∃ x : zeroSet p, ConnectedComponents.mk x = e j :=
      ConnectedComponents.surjective_coe (e j)
    choose x hx using hs
    have hinj : Function.Injective (ConnectedComponents.mk ∘ x) := by
      intro i j h
      exact e.injective (by simpa only [Function.comp_apply, hx] using h)
    have hb := sample_zeroSet_card_le hk hp x hinj
    simp only [Nat.card_fin] at hb
    exact Nat.not_succ_le_self c hb

/-- The component bound in degree-power form, including constant equations. -/
theorem componentCount_le_of_degree (p : ι → MvPolynomial σ ℝ) {k : ℕ}
    (hp : ∀ j, (p j).totalDegree ≤ k) :
    ENat.card (ConnectedComponents (zeroSet p)) ≤ (2 * max k 1) ^ Fintype.card σ := by
  classical
  cases isEmpty_or_nonempty σ with
  | inl h =>
    have : Subsingleton (zeroSet p) := inferInstance
    have := ConnectedComponents.surjective_coe.subsingleton (α := zeroSet p)
    have hone := ENat.card_le_card_of_injective (f := fun _ : ConnectedComponents (zeroSet p) => ())
      (fun _ _ _ => Subsingleton.elim _ _)
    rw [Fintype.card_of_isEmpty, pow_zero]
    exact hone.trans (by simp)
  | inr h =>
    let K := max k 1
    have hK : 0 < K := Nat.zero_lt_one.trans_le (le_max_right _ _)
    have hsharp := componentCount_le_milnor p hK (fun j => (hp j).trans (le_max_left k 1))
    refine hsharp.trans ?_
    change (↑(K * (2 * K - 1) ^ (Fintype.card σ - 1)) : ℕ∞) ≤ (↑(2 * K) : ℕ∞) ^ Fintype.card σ
    rw [← Nat.cast_pow, ENat.natCast_le_natCast]
    have hm : Fintype.card σ - 1 + 1 = Fintype.card σ :=
      Nat.sub_add_cancel Fintype.card_pos
    calc
      K * (2 * K - 1) ^ (Fintype.card σ - 1) ≤
          2 * K * (2 * K) ^ (Fintype.card σ - 1) := by
        apply Nat.mul_le_mul (by omega)
        exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = (2 * K) ^ Fintype.card σ := by rw [mul_comm, ← pow_succ, hm]

end RealAlgebraicSets
