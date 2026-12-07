import SchubertSandwich.SchubertIntersections.MonkEndpointParameters
import SchubertSandwich.SchubertIntersections.MonkShortIncidences

/-! # Common generic translates for both affine charts of the pencil -/

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation

/-- Reversing values and exchanging the last two conditions preserves the pencil degree. -/
theorem monkPencil_reverse_degree {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (hdegree : length w = length u + length v + 1) :
    length (v.trans Fin.revPerm) = length u + length (w.trans Fin.revPerm) + 1 := by
  have hv := length_trans_revPerm_add v
  have hw := length_trans_revPerm_add w
  omega

/-- Choose translates generic at both endpoints and avoiding all intersections of short degree. -/
theorem exists_monkPencilParameters {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hdegree : length w = length u + length v + 1) :
    ∃ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
      (∀ cut : Fin (n - 1), monkEndpointGood cut u v w hdegree gh) ∧
      (∀ cut : Fin (n - 1), monkEndpointGood cut u (w.trans Fin.revPerm) (v.trans Fin.revPerm)
        (monkPencil_reverse_degree hdegree) (gh.2, gh.1)) ∧
      matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n := by
  obtain ⟨p, hp, hpg⟩ := exists_allMonkEndpointPolynomial u v w hdegree
  obtain ⟨q, hq, hqg⟩ := exists_allMonkEndpointPolynomial u
    (w.trans Fin.revPerm) (v.trans Fin.revPerm) (monkPencil_reverse_degree hdegree)
  let flip : MatrixPairIndex n → MatrixPairIndex n := Sum.swap
  let r := MvPolynomial.rename flip q
  have hinj : Function.Injective flip := (Equiv.sumComm _ _).injective
  have hr : r ≠ 0 := by
    intro hzero
    apply hq
    apply MvPolynomial.rename_injective flip hinj
    exact hzero.trans (map_zero _).symm
  obtain ⟨gh, hpq, hshort⟩ := exists_parameterOpen_avoids_short (mul_ne_zero hp hr)
  change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) (p * r) ≠ 0 at hpq
  rw [map_mul] at hpq
  obtain ⟨hpgh, hrgh⟩ := mul_ne_zero_iff.mp hpq
  refine ⟨gh, hpg gh hpgh, hqg (gh.2, gh.1) ?_, hshort⟩
  have hflip : matrixPairEntries (gh.1.val, gh.2.val) ∘ flip =
      matrixPairEntries (gh.2.val, gh.1.val) := by
    funext i
    cases i <;> rfl
  change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val))
    (MvPolynomial.rename flip q) ≠ 0 at hrgh
  rwa [MvPolynomial.aeval_rename, hflip] at hrgh

private def exchangeIncidenceCoordinates {n : ℕ} {a b c : Equiv.Perm (Fin n)}
    (x : CellIncidenceIndex a b c → ℂ) : CellIncidenceIndex a c b → ℂ
  | .inl i => x (.inl i)
  | .inr (.inl i) => x (.inr (.inr (.inl i)))
  | .inr (.inr (.inl i)) => x (.inr (.inl i))
  | .inr (.inr (.inr (.inl i))) => x (.inr (.inr (.inr (.inr i))))
  | .inr (.inr (.inr (.inr i))) => x (.inr (.inr (.inr (.inl i))))

/-- The short polynomial incidence locus is invariant under exchanging the two frames. -/
theorem shortIncidence_swap_mem {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : matrixPairEntries (A, B) ∈ shortIncidenceParameterImages n) :
    matrixPairEntries (B, A) ∈ shortIncidenceParameterImages n := by
  simp only [shortIncidenceParameterImages, Set.mem_iUnion, Set.mem_image,
    Set.mem_univ, true_and, aeval_incidenceParameterPolynomials] at h ⊢
  obtain ⟨a, b, c, hlen, x, hx⟩ := h
  refine ⟨a, c, b, by omega, exchangeIncidenceCoordinates x, ?_⟩
  funext i
  cases i with
  | inl j => exact congrFun hx (Sum.inr j)
  | inr j => exact congrFun hx (Sum.inl j)

/-- Avoiding the short polynomial incidence locus is preserved in the reciprocal chart. -/
theorem shortIncidence_swap_not_mem {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : matrixPairEntries (A, B) ∉ shortIncidenceParameterImages n) :
    matrixPairEntries (B, A) ∉ shortIncidenceParameterImages n :=
  fun hswap => h (shortIncidence_swap_mem B A hswap)

end SchubertIntersections
