import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryDigits
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.Queries
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.QueryPolynomialMoments

/-! # The mixed-radix addresses of polynomial Sturm queries -/

namespace PolynomialSystems

/-- Bridge between coordinate-first address digits and the exponent-first polynomial slots. -/
def sparseSturmSlotEquiv (m : ℕ) : TernaryQuerySlot m ≃ Option (Fin 2 × Fin m) :=
  Equiv.optionCongr ((Equiv.prodComm _ _).trans (FiniteOrdinal.bit.index.prodCongr (Equiv.refl _)))

/-- Convert a whole addressed word while preserving its slot positions. -/
def sparseSturmQueryEquiv (m D : ℕ) :
    (Fin (sparseSturmSupport D) → TernaryQuerySlot m) ≃ SparseSturmQuery m D :=
  Equiv.piCongrRight fun _ => sparseSturmSlotEquiv m

/-- Address polynomial queries using coordinate-first digits and zero padding. -/
def sparseSturmQueryOrdinal (m D : ℕ) : FiniteOrdinal (SparseSturmQuery m D) :=
  FiniteOrdinal.comap (sparseSturmQueryEquiv m D).symm
    (sparseTernaryQueryOrdinal m (sparseSturmSupport D))

/-- The sparse query ordinal has the padded Sturm query count. -/
theorem sparseSturmQueryOrdinal_size (m D : ℕ) :
    (sparseSturmQueryOrdinal m D).size = sparseSturmQueryCount m D :=
  sparseTernaryQueryOrdinal_size m (sparseSturmSupport D)

/-- The polynomial for an encoded sparse Sturm query is the product of its slot factors. -/
theorem sparseSturmPolynomial_eq_slotProduct {K : Type*} [CommRing K] {m D : ℕ}
    (tests : Fin m → Polynomial K) (w : Fin (sparseSturmSupport D) → TernaryQuerySlot m) :
    sparseSturmPolynomial tests (sparseSturmQueryEquiv m D w) = sparseTernaryQueryProduct
      tests w := by
  unfold sparseSturmPolynomial sparseTernaryQueryProduct
  apply Finset.prod_congr rfl
  intro j _
  change ((sparseSturmSlotEquiv m) (w j)).elim 1 (fun p => tests p.2 ^ (p.1.val + 1)) =
    sparseTernarySlotFactor tests (w j)
  rcases w j with _ | ⟨i, flag⟩
  · rfl
  · cases flag <;> rfl

/-- The exact addressed polynomial query at a numeric bank slot. -/
def sparseSturmQueryAt (m D : ℕ) (id : Fin (sparseSturmQueryCount m D)) : SparseSturmQuery m D :=
  (sparseSturmQueryOrdinal m D).index.symm (id.cast (sparseSturmQueryOrdinal_size m D).symm)

/-- The canonical bank address of a bounded-support monomial. -/
def sparseSturmQueryId {m : ℕ} (D : ℕ) (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) :
    Fin (sparseSturmQueryCount m D) :=
  let query := sparseSturmQueryEquiv m D (sparseTernaryQueryEncode e h)
  ((sparseSturmQueryOrdinal m D).index query).cast (sparseSturmQueryOrdinal_size m D)

/-- A supported exponent vector's query identifier is the ordinal of its padded sparse encoding. -/
theorem sparseSturmQueryId_val {m D : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) :
    (sparseSturmQueryId D e h).val =
      ((sparseTernaryQueryOrdinal m (sparseSturmSupport D)).index (sparseTernaryQueryEncode
        e h)).val := by
  let E := sparseSturmQueryEquiv m D
  let I := (sparseTernaryQueryOrdinal m (sparseSturmSupport D)).index
  let w := sparseTernaryQueryEncode e h
  change (I (E.symm (E w))).val = (I w).val
  rw [E.symm_apply_apply]

/-- Decoding that identifier recovers the sparse query represented by the padded slots. -/
theorem sparseSturmQueryAt_id {m D : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) :
    sparseSturmQueryAt m D (sparseSturmQueryId D e h) =
      sparseSturmQueryEquiv m D (sparseTernaryQueryEncode e h) := by
  let q := sparseSturmQueryEquiv m D (sparseTernaryQueryEncode e h)
  let a := (sparseSturmQueryOrdinal m D).index q
  let hsize := sparseSturmQueryOrdinal_size m D
  change (sparseSturmQueryOrdinal m D).index.symm ((a.cast hsize).cast hsize.symm) = q
  rw [show (a.cast hsize).cast hsize.symm = a from Fin.ext rfl]
  exact (sparseSturmQueryOrdinal m D).index.symm_apply_apply q

/-- The bounded-support monomial is evaluated exactly at its canonical query address. -/
theorem sparseSturmPolynomial_id {K : Type*} [CommRing K] {m D : ℕ}
    (tests : Fin m → Polynomial K) (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) :
    sparseSturmPolynomial tests (sparseSturmQueryAt m D (sparseSturmQueryId D e h)) =
      ∏ i, tests i ^ (e i).val := by
  rw [sparseSturmQueryAt_id, sparseSturmPolynomial_eq_slotProduct, sparseTernaryQueryProduct_encode]

/-- Mapping coefficients by a ring homomorphism commutes with forming the sparse query
polynomial. -/
theorem sparseSturmPolynomial_map {K L : Type*} [CommRing K] [CommRing L]
    {m D : ℕ} (eval : K →+* L) (tests : Fin m → Polynomial K)
    (q : SparseSturmQuery m D) :
    (sparseSturmPolynomial tests q).map eval =
      sparseSturmPolynomial (fun i => (tests i).map eval) q := by
  change Polynomial.mapRingHom eval (sparseSturmPolynomial tests q) = _
  rw [sparseSturmPolynomial, map_prod, sparseSturmPolynomial]
  apply Finset.prod_congr rfl
  intro j _
  cases q j <;> simp

/-- Specializing the addressed sparse product gives precisely the required real root moment. -/
theorem determinantRealQuery_sparseSturm_id {K : Type*} [CommRing K] {m D : ℕ}
    (eval : K →+* ℝ) (p : Polynomial K) (hp : p.map eval ≠ 0)
    (tests : Fin m → Polynomial K) (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) :
    determinantRealQuery (p.map eval)
      ((sparseSturmPolynomial tests (sparseSturmQueryAt m D (sparseSturmQueryId D e h))).map eval) =
      signMoment (p.map eval).roots.toFinset
        (fun x i => SignType.sign (((tests i).map eval).eval x)) e := by
  rw [sparseSturmPolynomial_map, sparseSturmPolynomial_id]
  exact determinantRealQuery_eq_signMoment (p.map eval) hp (fun i => (tests i).map eval) e

end PolynomialSystems
