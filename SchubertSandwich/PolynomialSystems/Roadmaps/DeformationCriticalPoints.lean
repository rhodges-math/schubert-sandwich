import SchubertSandwich.PolynomialSystems.Roadmaps.PowerSupportReduction
import SchubertSandwich.PolynomialSystems.Roadmaps.QuantitativeQuotient
import SchubertSandwich.PolynomialSystems.Roadmaps.HomogeneousDeterminant
import SchubertSandwich.PolynomialSystems.Roadmaps.PowerDeformation
import SchubertSandwich.PolynomialSystems.Roadmaps.GoodRankSpecialization

/-! # Finiteness of the critical system for a power deformation -/

namespace PolynomialSystems

open Finset Matrix MvPolynomial

variable {K : Type*} [Field K] {m k : ℕ}

private theorem totalDegree_det_le {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) {d : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro perm _
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc
    _ ≤ ∑ _i : ι, d := sum_le_sum fun i _ => hA (perm i) i
    _ = _ := by simp

private noncomputable def jacobianMinor (f : Fin (m + 1) → MvPolynomial (Fin k) K)
    (col : Fin (m + 1) → Fin k) : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin k) K) :=
  Matrix.of fun i j => pderiv (col j) (f i)

private theorem aeval_jacobianMinor_det_eq_zero
    (f : Fin (m + 1) → MvPolynomial (Fin k) K) (x : Fin k → K) (multiplier : Fin (m + 1) → K)
    (hmultiplier : multiplier ≠ 0) (h : ∀ j : Fin k, ∑ i : Fin (m + 1), multiplier i * aeval x
      (pderiv j (f i)) = 0)
    (col : Fin (m + 1) → Fin k) :
    aeval x (jacobianMinor f col).det = 0 := by
  rw [AlgHom.map_det]
  apply exists_vecMul_eq_zero_iff.mp
  refine ⟨multiplier, hmultiplier, ?_⟩
  funext j
  simpa [Matrix.vecMul, dotProduct, jacobianMinor] using h (col j)

/-- Weighted leading power forms with a good-rank matrix give at most
`(d * (m + 1)) ^ k` base points with a Lagrange multiplier relation. -/
theorem finite_criticalSet_of_goodLeadingPower [CharZero K]
    (rows : Fin (m + 1) → MvPolynomial (Fin k) K)
    (B : Matrix (Fin (m + 1)) (Fin k) K) (hB : HasGoodRank B)
    {d : ℕ} (hd : 0 < d) (hdegree : ∀ i, (rows i).totalDegree ≤ d)
    (hleadingForm : ∀ i, homogeneousComponent d (rows i) = weightedPowerPolynomial (B i) d) :
    let critical := {x : Fin k → K | (∀ i : Fin m, aeval x (rows i.succ) = 0) ∧
      ∃ multiplier : Fin (m + 1) → K, multiplier ≠ 0 ∧
        ∀ j : Fin k, ∑ i : Fin (m + 1), multiplier i * aeval x (pderiv j (rows i)) = 0}
    critical.Finite ∧ critical.ncard ≤ (d * (m + 1)) ^ k := by
  dsimp only
  let f (i : Fin m) := rows i.succ
  let J := Fin m ⊕ (Fin (m + 1) → Fin k)
  let polys : J → MvPolynomial (Fin k) K :=
    Sum.elim f (fun col => (jacobianMinor rows col).det)
  let degree : J → ℕ := Sum.elim (fun _ => d) (fun _ => (m + 1) * (d - 1))
  have hpolysDegree (i : J) : (polys i).totalDegree ≤ degree i := by
    cases i with
    | inl i => exact hdegree i.succ
    | inr col =>
      change (jacobianMinor rows col).det.totalDegree ≤ (m + 1) * (d - 1)
      simpa only [Fintype.card_fin] using totalDegree_det_le (jacobianMinor rows col)
        (fun i j => totalDegree_pderiv_le_pred _ _ (hdegree i))
  let I := Ideal.span (Set.range polys)
  let ITop := Ideal.span (Set.range (fun i => homogeneousComponent (degree i) (polys i)))
  let ATop := MvPolynomial (Fin k) K ⧸ ITop
  let proj := Ideal.Quotient.mkₐ K ITop
  let y (j : Fin k) := proj (X j ^ d)
  have hC (a : K) : proj (C a) = algebraMap K ATop a := proj.commutes a
  have htop (i : J) : proj (homogeneousComponent (degree i) (polys i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have hpow (i : Fin m) : ∑ j : Fin k, algebraMap K ATop (B i.succ j) * y j = 0 := by
    have hz := htop (Sum.inl i)
    change proj (homogeneousComponent d (rows i.succ)) = 0 at hz
    rw [hleadingForm] at hz
    simpa only [weightedPowerPolynomial, map_sum, map_mul, hC,
      y] using hz
  have hprod (s : Finset (Fin k)) (hs : s.card = m + 1) : ∏ j ∈ s, y j = 0 := by
    let e : Fin (m + 1) ≃ s := (Equiv.cast (congrArg Fin
      ((Fintype.card_coe s).trans hs).symm)).trans (Fintype.equivFin s).symm
    let selected := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
    let col : Fin (m + 1) → Fin k := selected
    let A := jacobianMinor rows col
    let T := Matrix.of (fun i j => homogeneousComponent (d - 1) (A i j))
    let rowScale : Fin (m + 1) → K := fun _ => d
    let colScale (j : Fin (m + 1)) : MvPolynomial (Fin k) K := X (col j) ^ (d - 1)
    have hminor := htop (Sum.inr col)
    change proj (homogeneousComponent ((m + 1) * (d - 1)) A.det) = 0 at hminor
    have hdet : homogeneousComponent ((m + 1) * (d - 1)) A.det = T.det := by
      simpa only [Fintype.card_fin] using homogeneousComponent_det_of_degree_le A
        (fun i j => totalDegree_pderiv_le_pred _ _ (hdegree i))
    have hmatrix : T = diagonal (C ∘ rowScale) *
        (C : K →+* MvPolynomial (Fin k) K).mapMatrix (B.submatrix id col) *
        diagonal colScale := by
      refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, T, Matrix.of_apply, A, jacobianMinor,
        homogeneousComponent_pderiv_pred _ _ hd, Matrix.mul_diagonal, Matrix.diagonal_mul,
        submatrix_apply, id_eq, colScale, Function.comp_apply]
      rw [hleadingForm, pderiv_weightedPowerPolynomial, map_mul]
    have hdK : (d : K) ≠ 0 := by exact_mod_cast hd.ne'
    have hrow : (∏ i, rowScale i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hdK
    have hB' : (B.submatrix id col).det ≠ 0 :=
      hB (m + 1) (Function.Embedding.refl _) selected
    rw [hdet, hmatrix, det_mul, det_mul, det_diagonal, det_diagonal, ← RingHom.map_det,
      Function.comp_def, ← map_prod, ← map_mul, map_mul] at hminor
    have hunit : IsUnit (proj (C ((∏ i, rowScale i) * (B.submatrix id col).det))) :=
      ((isUnit_iff_ne_zero.mpr (mul_ne_zero hrow hB')).map
        (C : K →+* MvPolynomial (Fin k) K)).map proj
    have hz : proj (∏ j, colScale j) = 0 :=
      hunit.mul_left_cancel (hminor.trans (mul_zero _).symm)
    calc
      _ = ∏ j : s, y j := (Finset.prod_coe_sort _ _).symm
      _ = ∏ j : Fin (m + 1), y (col j) :=
        (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
      _ = proj ((∏ j, colScale j) * ∏ j, X (col j)) := by
        rw [← Finset.prod_mul_distrib, map_prod]
        apply Finset.prod_congr rfl
        intro j _
        change proj (X (col j) ^ d) =
          proj (X (col j) ^ (d - 1) * X (col j))
        rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos hd]
      _ = 0 := by rw [map_mul, hz, zero_mul]
  have hpure := power_eq_zero_of_goodRank_and_squarefree (B.submatrix Fin.succ id)
    (hB.submatrix (Fin.succEmb m) (Function.Embedding.refl _)) y hpow hprod
  have hleading (j : Fin k) : X j ^ (d * (m + 1)) ∈ ITop := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change proj (X j ^ (d * (m + 1))) = 0
    rw [pow_mul, map_pow]
    exact hpure j
  have hD : 0 < d * (m + 1) := Nat.mul_pos hd (by omega)
  choose tails htailsdegree htails using
    fun j => exists_lower_terms_of_homogeneous_power polys degree hpolysDegree j hD (hleading j)
  obtain ⟨hfinite, hcard⟩ := finite_zeroLocus_card_of_powerRelations I tails
    htailsdegree htails
  have hsubset : {x : Fin k → K | (∀ i, aeval x (f i) = 0) ∧
      ∃ multiplier : Fin (m + 1) → K, multiplier ≠ 0 ∧
        ∀ j : Fin k, ∑ i : Fin (m + 1), multiplier i * aeval x (pderiv j (rows i)) = 0} ⊆
      zeroLocus K I := by
    intro x hx
    obtain ⟨hx, multiplier, hmultiplier, hgrad⟩ := hx
    change x ∈ zeroLocus K (Ideal.span (Set.range polys))
    rw [zeroLocus_span]
    intro P hP
    obtain ⟨i, rfl⟩ := hP
    cases i with
    | inl i => exact hx i
    | inr col => exact aeval_jacobianMinor_det_eq_zero _ x multiplier hmultiplier hgrad col
  refine ⟨hfinite.subset hsubset, (Set.ncard_le_ncard hsubset hfinite).trans ?_⟩
  simpa only [Fintype.card_fin] using hcard

end PolynomialSystems
