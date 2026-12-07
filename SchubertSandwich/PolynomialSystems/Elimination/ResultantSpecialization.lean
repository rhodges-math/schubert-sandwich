import SchubertSandwich.PolynomialSystems.Elimination.RegularResultantPencil
import SchubertSandwich.PolynomialSystems.Elimination.RegularProjectiveProduct
import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveFactorLimit

/-! # Specialization of the projective resultant factorization -/

namespace PolynomialSystems

open MvPolynomial Set Filter Topology

variable {n d : ℕ}

private theorem continuous_parameter_resultant (F : Fin n → MvPolynomial (Fin n) (Polynomial ℂ))
    (d : ℕ) : Continuous (fun z : ℂ × (Option (Fin n) → ℂ) =>
      aeval z.2 (symbolicResultant (fun i => specializePolynomial z.1 (F i)) d)) := by
  have h (z : ℂ × (Option (Fin n) → ℂ)) :
      specializePolynomial z.1 (symbolicResultant F d) =
        symbolicResultant (fun i => specializePolynomial z.1 (F i)) d :=
    map_symbolicResultant (Polynomial.evalRingHom z.1) F d
  simpa only [h] using continuous_specialized_aeval (symbolicResultant F d)

private theorem tendsto_continuous_fixed_parameter {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X × Y → Z} (hf : Continuous f) {t : ℕ → X} {a : X}
    (ht : Tendsto t atTop (𝓝 a)) (u : Y) :
    Tendsto (fun k => f (t k, u)) atTop (𝓝 (f (a, u))) :=
  (hf.tendsto (a, u)).comp (ht.prodMk_nhds tendsto_const_nhds)

/-- A nonzero symbolic resultant factors into exactly `d^n` linear forms whose
coordinates are common projective zeros, counting repetitions. -/
theorem exists_projective_resultant_factors (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hd : 0 < d) (hf : ∀ i, (f i).totalDegree ≤ d) (hR : symbolicResultant f d ≠ 0) :
    ∃ (v : Fin (d ^ n) → Option (Fin n) → ℂ) (s : ℂ), s ≠ 0 ∧
      (∀ i, ‖v i‖ = 1) ∧ (∀ i j, aeval (v i) (homogenizeAt d (f j)) = 0) ∧
      symbolicResultant f d = C s * ∏ i, projectiveLinear (v i) := by
  obtain ⟨J, q, hJ, hq₀, hreg⟩ := exists_regular_resultant_pencil f hd hf
  let F := fun i => polynomialLine (J i) (f i)
  let fs := fun t i => specializePolynomial t (F i)
  have hdegree (t : ℂ) (i : Fin n) : (fs t i).totalDegree ≤ d :=
    specializePolynomial_line_degree_le (hJ i) (hf i) t
  have h1 (i : Fin n) : fs 1 i = f i := specializePolynomial_line_one _ _
  have hf1 : fs 1 = f := funext h1
  let bad := {t : ℂ | q.IsRoot t}
  have hq : q ≠ 0 := fun h => hq₀ (by simp [h])
  have hbad : bad.Finite := Polynomial.finite_setOfPred_isRoot hq
  have hmem : (1 : ℂ) ∈ closure (badᶜ) := hbad.countable.dense_compl ℝ 1
  obtain ⟨t, ht, htlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hproducts (k : ℕ) : ∃ (v : Fin (d ^ n) → Option (Fin n) → ℂ) (s : ℂ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i j, aeval (v i) (homogenizeAt d (fs (t k) j)) = 0) ∧
      symbolicResultant (fs (t k)) d = C s * ∏ i, projectiveLinear (v i) := by
    have h := hreg (t k) (ht k)
    apply exists_regular_projective_product hd _ (hdegree _) _ h.2.2.1
    intro he
    apply h.2.2.2
    rw [← aeval_symbolicResultant, he, map_zero]
  choose w a hw hzero hprod using hproducts
  let S : Set (Fin (d ^ n) → Option (Fin n) → ℂ) := {v | ∀ i, ‖v i‖ = 1}
  have hS : IsCompact S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using
      (isCompact_pi_infinite (fun _ : Fin (d ^ n) => isCompact_sphere (0 : Option (Fin n) → ℂ) 1))
  obtain ⟨v, hv, φ, hφ, hvlim⟩ := hS.tendsto_subseq hw
  have htf : Tendsto (t ∘ φ) atTop (𝓝 1) := htlim.comp hφ.tendsto_atTop
  have hv0 (i : Fin (d ^ n)) : v i ≠ 0 := by
    intro he
    exact zero_ne_one (by simpa only [he, norm_zero] using hv i)
  have hz (i : Fin (d ^ n)) (j : Fin n) : aeval (v i) (homogenizeAt d (f j)) = 0 := by
    have hjoint : Continuous (fun z : ℂ × (Option (Fin n) → ℂ) =>
        aeval z.2 (homogenizeAt d (fs z.1 j))) := by
      simpa only [fs, specializePolynomial, map_homogenizeAt] using
        continuous_specialized_aeval (homogenizeAt d (F j))
    have hvl : Tendsto (fun k => w (φ k) i) atTop (𝓝 (v i)) :=
      ((continuous_apply i).tendsto v).comp hvlim
    have hl := (hjoint.tendsto (1, v i)).comp (htf.prodMk_nhds hvl)
    rw [h1] at hl
    apply tendsto_nhds_unique hl
    apply tendsto_const_nhds.congr'
    filter_upwards [] with k
    exact (hzero (φ k) i j).symm
  have hr (u : Option (Fin n) → ℂ) :
      Tendsto (fun k => aeval u (symbolicResultant (fs (t (φ k))) d)) atTop
        (𝓝 (aeval u (symbolicResultant f d))) := by
    rw [← hf1]
    let evalAt : ℂ × (Option (Fin n) → ℂ) → ℂ :=
      fun z => aeval z.2 (symbolicResultant (fs z.1) d)
    change Tendsto (fun k => evalAt ((t ∘ φ) k, u)) atTop (𝓝 (evalAt (1, u)))
    have hEvalAt : Continuous evalAt := continuous_parameter_resultant F d
    exact tendsto_continuous_fixed_parameter hEvalAt htf u
  have hhom : (symbolicResultant f d).IsHomogeneous (Fintype.card (Fin (d ^ n))) :=
    by simpa only [Fintype.card_fin] using symbolicResultant_degree f d
  obtain ⟨s, hs, he⟩ := projective_factorization_of_limit (symbolicResultant f d) hhom hR
    (fun k => symbolicResultant (fs (t (φ k))) d) (a ∘ φ) (w ∘ φ) v hv0 hvlim hr
    (fun k => hprod (φ k))
  exact ⟨v, s, hs, hv, hz, he⟩

end PolynomialSystems
