import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.RootBudget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.OrderedRootList

/-! # Approximate each distinct real root of a nonzero integral projection -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial

/-- The finite rational real-root output list for an integral projection. -/
noncomputable def neffIntegralRealRootList (p : ℤ[X]) (width precision : ℕ) : List ℚ :=
  (neffProjectionBudget p width precision).realRootList (neffProjectionFactor p)

/-- Output coordinates match exactly the distinct real roots, with an explicit
separation weaker than that of every distinct pair. -/
theorem neffIntegralRealRootList_spec {p : ℤ[X]} (hp : p ≠ 0) (width precision : ℕ)
    (hcoeff : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) :
    let estimates := neffIntegralRealRootList p width precision
    let degree := (neffProjectionFactor p).natDegree
    let σ := (1 / 2 : ℝ) ^ integerRootSeparationBits degree (integerMonicFactorCoefficientBits
      p.natDegree width)
    ∃ exactValues : Fin estimates.length → ℝ, Function.Injective exactValues ∧
      (∀ x : ℝ, (p.map (Int.castRingHom ℝ)).IsRoot x ↔ ∃ i, exactValues i = x) ∧
      (∀ i, |(estimates.get i : ℝ) - exactValues i| ≤ (1 / 2 : ℝ) ^ precision) ∧
      ∀ i j, exactValues i ≠ exactValues j → σ ≤ |exactValues i - exactValues j| := by
  let estimates := neffIntegralRealRootList p width precision
  let q := neffProjectionFactor p
  let qR := q.map (Rat.castHom ℝ)
  let Q := qR.map Complex.ofRealHom
  let b := neffProjectionBudget p width precision
  let s := integerRootSeparationBits q.natDegree (integerMonicFactorCoefficientBits
    p.natDegree width)
  let σ := (1 / 2 : ℝ) ^ s
  have hV := neffProjectionFactor_valid hp width precision hcoeff
  have hb : b.Guard ((2 : ℝ) ^ (width + 1)) σ :=
    neffInputRecursionBudget_guard q.natDegree (width + 1) s precision
  have hE := neffInputRecursionBudget_error q.natDegree (width + 1) s precision
  have hs : qR.Separable := (separable_map Complex.ofRealHom).mp hV.separable
  have h := b.realRootList_accuracy hb hV
  have h' : Multiset.Rel (fun x y : ℝ => |x - y| ≤ (1 / 2 : ℝ) ^ precision)
      qR.roots (estimates.map (Rat.castHom ℝ) : Multiset ℝ) :=
    h.mono (fun _ _ _ _ hxy => hxy.trans hE)
  obtain ⟨values, hval, hinj, herror⟩ := exists_realRootArray_of_matchedList hs estimates h'
  have hq₀ : p.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℚ) from
      Int.cast_injective)).mpr hp
  have hq : qR ≠ 0 := (hV.monic.map (Rat.castHom ℝ)).ne_zero
  have hroot (x : ℝ) : qR.IsRoot x ↔ (p.map (Int.castRingHom ℝ)).IsRoot x := by
    have h := normalizedDeterminantSquarefree_isRoot (Rat.castHom ℝ) hq₀ x
    have he : (p.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) = p.map (Int.castRingHom ℝ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [he] at h
    exact h
  refine ⟨values, hinj, ?_, herror, ?_⟩
  · intro x
    rw [← hroot, ← mem_roots hq, ← hval]
    exact List.mem_ofFn
  · intro i j hij
    have hvalroot (i : Fin estimates.length) : qR.IsRoot (values i) := by
      rw [← mem_roots hq, ← hval]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have hvalrootC (i : Fin estimates.length) : Q.IsRoot (values i : ℂ) := by
      change (qR.map Complex.ofRealHom).eval (Complex.ofRealHom (values i)) = 0
      rw [Polynomial.eval_map_apply, show qR.eval (values i) = 0 from hvalroot i, map_zero]
    have hsep := hV.separated (values i : ℂ) (values j : ℂ) (hvalrootC i) (hvalrootC j)
      (fun e => hij (Complex.ofReal_injective e))
    change b.nodeSeparation σ q.natDegree ≤ _ at hsep
    have hd : b.initialDegree = q.natDegree := rfl
    rw [NeffRecursionBudget.nodeSeparation, hd, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul,
      sub_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hsep
    exact hsep

end PolynomialSystems
