import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmTreeElimination

/-! # Qualitative transfer for polynomial formulas in ordered fields -/
namespace PolynomialSystems

open MvPolynomial

private theorem signTestInField_map {K L : Type*} [Field K] [LinearOrder K] [Field L]
    [LinearOrder L]
    (f : K →+* L) (hf : StrictMono f) (s : SignTest) (a : K) :
    signTestInField s (f a) ↔ signTestInField s a := by
  cases s
  · simpa only [signTestInField, map_zero] using (hf.lt_iff_lt (a := a) (b := 0))
  · simpa only [signTestInField, map_zero] using (hf.le_iff_le (a := a) (b := 0))
  · simpa only [signTestInField, map_zero] using (hf.injective.eq_iff (a := a) (b := 0))
  · simpa only [signTestInField, map_zero] using (not_congr (hf.injective.eq_iff (a := a) (b := 0)))
  · simpa only [signTestInField, map_zero] using (hf.le_iff_le (a := 0) (b := a))
  · simpa only [signTestInField, map_zero] using (hf.lt_iff_lt (a := 0) (b := a))

/-- Polynomial sign formulas are preserved and reflected by an ordered field embedding. -/
theorem PolynomialSignTree.holds_along_embedding {K L : Type*}
    [Field K] [LinearOrder K] [Field L] [LinearOrder L]
    (f : K →+* L) (hf : StrictMono f) {n : ℕ} (p : PolynomialSignTree n) (x : Fin n → K) :
    p.holds (f ∘ x) ↔ p.holds x := by
  induction p with
  | truth v => rfl
  | test s poly =>
    have hcast : f.comp (Int.castRingHom K) = Int.castRingHom L := by
      ext a
      simp
    have he := eval₂_comp_left f (Int.castRingHom K) x poly
    rw [hcast] at he
    change signTestInField s (eval₂ (Int.castRingHom L) (f ∘ x) poly) ↔ _
    rw [← he]
    exact signTestInField_map f hf s _
  | neg p ih => exact not_congr ih
  | conj p q hp hq => exact and_congr hp hq
  | disj p q hp hq => exact or_congr hp hq

/-- A first-order polynomial formula with its free variable count. -/
inductive OrderedPolynomialFormula : ℕ → Type
  | quantifierFree {n : ℕ} (body : PolynomialSignTree n) : OrderedPolynomialFormula n
  | neg {n : ℕ} (body : OrderedPolynomialFormula n) : OrderedPolynomialFormula n
  | conj {n : ℕ} (left right : OrderedPolynomialFormula n) : OrderedPolynomialFormula n
  | disj {n : ℕ} (left right : OrderedPolynomialFormula n) : OrderedPolynomialFormula n
  | exists' {n : ℕ} (body : OrderedPolynomialFormula (n + 1)) : OrderedPolynomialFormula n
  | forall' {n : ℕ} (body : OrderedPolynomialFormula (n + 1)) : OrderedPolynomialFormula n

/-- Interpret the quantified polynomial formula in an ordered field. -/
def OrderedPolynomialFormula.holds {K : Type*} [Field K] [LinearOrder K] :
    {n : ℕ} → OrderedPolynomialFormula n → (Fin n → K) → Prop
  | _, .quantifierFree body, x => body.holds x
  | _, .neg body, x => ¬body.holds x
  | _, .conj p q, x => p.holds x ∧ q.holds x
  | _, .disj p q, x => p.holds x ∨ q.holds x
  | _, .exists' body, x => ∃ a : K, body.holds (Fin.cons a x)
  | _, .forall' body, x => ∀ a : K, body.holds (Fin.cons a x)

/-- Eliminate all quantifiers by recursively projecting one variable. -/
noncomputable def OrderedPolynomialFormula.eliminate :
    {n : ℕ} → OrderedPolynomialFormula n → PolynomialSignTree n
  | _, .quantifierFree body => body
  | _, .neg body => .neg body.eliminate
  | _, .conj p q => .conj p.eliminate q.eliminate
  | _, .disj p q => .disj p.eliminate q.eliminate
  | _, .exists' body => body.eliminate.eliminateExists
  | _, .forall' body => .neg ((PolynomialSignTree.neg body.eliminate).eliminateExists)

/-- The elimination preserves truth over every field in the ordered real closure tower. -/
theorem OrderedPolynomialFormula.holds_eliminate {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {n : ℕ} (f : OrderedPolynomialFormula n) (x : Fin n → K) :
    f.eliminate.holds x ↔ f.holds x := by
  induction f with
  | quantifierFree body => rfl
  | neg body ih => exact not_congr (ih x)
  | conj p q hp hq => exact and_congr (hp x) (hq x)
  | disj p q hp hq => exact or_congr (hp x) (hq x)
  | exists' body ih =>
    exact (body.eliminate.eliminateExists_holds hK x).trans (exists_congr (fun a => ih _))
  | forall' body ih =>
    change ¬(PolynomialSignTree.neg body.eliminate).eliminateExists.holds x ↔ _
    rw [PolynomialSignTree.eliminateExists_holds hK, not_exists]
    exact forall_congr' (fun a => (not_not).trans (ih (Fin.cons a x)))

/-- First-order polynomial formulas are preserved and reflected by an ordered
embedding between any two fields in the real closure construction. -/
theorem OrderedPolynomialFormula.holds_along_embedding {K L : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) (hL : RealAlgebraicSets.HasQuadraticFactors L)
    (f : K →+* L) (hf : StrictMono f) {n : ℕ} (body : OrderedPolynomialFormula n) (x : Fin n → K) :
    body.holds (f ∘ x) ↔ body.holds x :=
  (body.holds_eliminate hL (f ∘ x)).symm.trans
    ((body.eliminate.holds_along_embedding f hf x).trans (body.holds_eliminate hK x))

end PolynomialSystems
