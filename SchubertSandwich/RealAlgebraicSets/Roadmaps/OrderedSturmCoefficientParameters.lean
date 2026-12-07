import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableSets

/-! # Taking arbitrary ordered-field coefficients as formula parameters -/
namespace PolynomialSystems

open MvPolynomial

private def SignFormula.toPolynomialTree {a n : ℕ}
    (p : Fin a → MvPolynomial (Fin n) ℤ) (tests : Fin a → SignTest) :
    SignFormula a → PolynomialSignTree n
  | .truth v => .truth v
  | .atom i => .test (tests i) (p i)
  | .neg f => .neg (toPolynomialTree p tests f)
  | .conj f g => .conj (toPolynomialTree p tests f) (toPolynomialTree p tests g)
  | .disj f g => .disj (toPolynomialTree p tests f) (toPolynomialTree p tests g)

private theorem SignFormula.holds_toPolynomialTree {K : Type*} [Field K] [LinearOrder K]
    {a n : ℕ} (p : Fin a → MvPolynomial (Fin n) ℤ) (tests : Fin a → SignTest)
    (f : SignFormula a) (x : Fin n → K) :
    (f.toPolynomialTree p tests).holds x ↔ f.holds (fun i =>
      signTestInField (tests i) (eval₂ (Int.castRingHom K) x (p i))) := by
  induction f with
  | truth _ => rfl
  | atom _ => rfl
  | neg _ ih => exact not_congr ih
  | conj _ _ hf hg => exact and_congr hf hg
  | disj _ _ hf hg => exact or_congr hf hg

/-- A finite polynomial sign description over a field can be written
using integer polynomials with its coefficients as fixed parameters. -/
theorem exists_parameterized_signFormula {K : Type*} [Field K]
    {a n : ℕ} (p : Fin a → MvPolynomial (Fin n) K) (tests : Fin a → SignTest) (f : SignFormula a) :
    ∃ S : PolynomiallyDefinableSet K n, ∀ (L : Type*) [Field L] [LinearOrder L]
      (g : K →+* L) (x : Fin n → L),
      x ∈ (S.mapParameters g).points ↔ f.holds (fun i => signTestInField (tests i) (eval₂ g x
        (p i))) := by
  classical
  let J := Σ i : Fin a, ↥(p i).support
  let m := Fintype.card J
  let e : Fin m ≃ J := (Fintype.equivFin J).symm
  let c (j : Fin m) := (p (e j).1).coeff (e j).2.val
  let q (i : Fin a) : MvPolynomial (Fin (m + n)) ℤ :=
    ∑ u : ↥(p i).support, X (originalIndex m n (e.symm ⟨i, u⟩)) *
      ∏ j : Fin n, X (prependedIndex m n j) ^ (u.val j)
  let S : PolynomiallyDefinableSet K n := ⟨m, c, .quantifierFree (f.toPolynomialTree q tests)⟩
  refine ⟨S, fun L _ _ g x => ?_⟩
  let env := prependVector (g ∘ c) n x
  change (f.toPolynomialTree q tests).holds env ↔ _
  rw [SignFormula.holds_toPolynomialTree]
  have hq (i : Fin a) : eval₂ (Int.castRingHom L) env (q i) = eval₂ g x (p i) := by
    let h := eval₂Hom (Int.castRingHom L) env
    change h (q i) = eval₂ g x (p i)
    conv_rhs => rw [(p i).as_sum]
    simp only [q, map_sum, eval₂_sum]
    conv_rhs => rw [← Finset.sum_coe_sort (p i).support]
    apply Finset.sum_congr rfl
    intro u _
    simp only [map_mul, map_prod, map_pow, h, eval₂Hom_X', MvPolynomial.eval₂_monomial]
    have hc :
        env (originalIndex m n (e.symm ⟨i, u⟩)) = g ((p i).coeff u.val) := by
      rw [show env = prependVector (g ∘ c) n x from rfl, prependVector_originalIndex]
      exact congrArg (fun z : J => g ((p z.1).coeff z.2.val)) (e.apply_symm_apply ⟨i, u⟩)
    rw [hc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    apply Finset.prod_congr rfl
    intro j _
    rw [show env (prependedIndex m n j) = x j from prependVector_prependedIndex _ _ _ _]
  simp only [hq]

end PolynomialSystems
