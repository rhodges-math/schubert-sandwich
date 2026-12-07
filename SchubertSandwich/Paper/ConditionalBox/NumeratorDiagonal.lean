import SchubertSandwich.Paper.ConditionalBox.NumeratorScalars
import SchubertSandwich.Paper.ConditionalBox.MatrixNumerator

/-! # Clear the terminal diagonal using its own angle coordinates -/

noncomputable section

namespace Sandwich

open CompactIncidence MvPolynomial

private theorem boxPhase_support_split {d n : ℕ} (e : Fin n ↪ Fin d) (i : Fin n) :
    let s := Finset.univ.map e
    let t := s \ {e i}
    t ∪ {e i} = s ∧ t.card + 1 = s.card := by
  intro s t
  have hi : e i ∈ s := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hu : t ∪ {e i} = s := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hi)
  have hd : Disjoint t ({e i} : Finset (Fin d)) := Finset.sdiff_disjoint
  refine ⟨hu, ?_⟩
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_singleton] at hc
  exact hc.symm

/-- Each phase entry contributes its own quadratic and pads with the unused diagonal quadratics. -/
def targetBoxPhaseDiagonalNumerator {d n : ℕ}
    (negative : Fin d → Bool) (e : Fin n ↪ Fin d) :
    BoxMatrixNumerator (Finset.univ.map e) (fun x =>
      phaseDiagonal (fun i => rationalSemicircleAngle (negative (e i)) (x (e i)))) := by
  let s := Finset.univ.map e
  let diag i := slabDenominatorFactors (s \ {e i}) * boxPhaseNumerator (negative (e i)) false (e i)
  refine ⟨Matrix.diagonal diag, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      have hc := (boxPhase_support_split e i).2
      change (s \ {e i}).card + 1 = s.card at hc
      calc
        _ ≤ 2 * (s \ {e i}).card + 2 := (totalDegree_mul _ _).trans
          (Nat.add_le_add (slabDenominatorFactors_degree (s \ {e i}))
            (boxPhaseNumerator_degree (negative (e i)) false (e i)))
        _ = 2 * s.card := by omega
    · simp [Matrix.diagonal_apply_ne _ h]
  · intro x
    ext i j
    by_cases h : i = j
    · subst j
      let t := s \ {e i}
      have hu := (boxPhase_support_split e i).1
      change t ∪ {e i} = s at hu
      have hd : Disjoint t ({e i} : Finset (Fin d)) := Finset.sdiff_disjoint
      have hDen : slabDenominatorValue s x = slabDenominatorValue t x * (1 + x (e i)^2) := by
        rw [← hu, slabDenominatorValue_union hd]
        simp [slabDenominatorValue]
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, phaseDiagonal,
        diag, map_mul, slabDenominatorFactors_eval, boxPhaseNumerator_eval,
        Bool.false_eq_true, ite_false, Complex.real_smul]
      change (slabDenominatorValue t x : ℂ) * _ = (slabDenominatorValue s x : ℂ) * _
      rw [hDen, Complex.ofReal_mul]
      push_cast
      ring
    · simp [Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, phaseDiagonal]

end Sandwich
