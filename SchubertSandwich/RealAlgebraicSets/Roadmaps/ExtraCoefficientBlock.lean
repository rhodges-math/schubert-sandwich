import SchubertSandwich.RealAlgebraicSets.Roadmaps.SymbolicCoefficientBlocks

/-! # Adding unused parameters to a polynomial family -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {m n r : ℕ}

/-- Add a block of unused parameters between the old parameter block
and the polynomial variables. -/
noncomputable def extendCoefficientBlock (q : MvPolynomial (Fin (m + n)) ℤ) :
    MvPolynomial (Fin (m + r + n)) ℤ :=
  rename (prependVector (originalIndex (m + r) n ∘ originalIndex m r) n (prependedIndex (m +
    r) n)) q

/-- The added parameter values have no effect on specialization. -/
theorem specialize_extendCoefficientBlock (c : Fin m → K) (v : Fin r → K)
    (q : MvPolynomial (Fin (m + n)) ℤ) :
    specializeCoefficientBlock (prependVector c r v) (extendCoefficientBlock q) =
      specializeCoefficientBlock c q := by
  let f : Fin (m + n) → Fin (m + r + n) :=
    prependVector (originalIndex (m + r) n ∘ originalIndex m r) n (prependedIndex (m + r) n)
  change ((specializeCoefficientBlock (prependVector c r v)).comp (rename f).toRingHom) q =
    specializeCoefficientBlock c q
  have h : (specializeCoefficientBlock (prependVector c r v)).comp (rename f).toRingHom =
      specializeCoefficientBlock c := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [specializeCoefficientBlock]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
      rcases mem_originalIndex_or_prependedIndex j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp [f, Function.comp_apply]
      · simp [f]
  rw [h]

end PolynomialSystems
