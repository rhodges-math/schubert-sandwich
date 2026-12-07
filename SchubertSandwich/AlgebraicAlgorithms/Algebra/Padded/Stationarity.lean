import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.GradientGram

/-! # Stationarity polynomial in a fixed collection of row slots -/

namespace PolynomialSystems

open Matrix MvPolynomial
open scoped Classical

variable {σ R : Type*} [Fintype σ] [CommRing R] {m slots : ℕ}

/-- A bounded index loop reads the squares of the distinct active constraints. -/
noncomputable def activeRowSquares (g : LiftedSignTest (Fin m) → MvPolynomial σ R)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) : MvPolynomial σ R :=
  ∑ i : Fin slots, if firstActiveRow rows i then ((rows i).elim 0 g) ^ 2 else 0

omit [Fintype σ] in
private theorem activeRowSquares_eq (g : LiftedSignTest (Fin m) → MvPolynomial σ R)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    activeRowSquares g rows = ∑ j ∈ addressedActiveSet rows, (g j) ^ 2 := by
  unfold activeRowSquares
  rw [← Finset.sum_filter]
  have h := Fintype.sum_equiv (activeRowEquiv rows)
    (fun i : {i // firstActiveRow rows i} => ((rows i.val).elim 0 g) ^ 2)
    (fun a : {a // a ∈ addressedActiveSet rows} => (g a.val) ^ 2)
    (fun i => by rw [activeRowEquiv_row rows i]; rfl)
  calc
    _ = ∑ i : {i // firstActiveRow rows i}, ((rows i.val).elim 0 g) ^ 2 :=
      Finset.sum_subtype _ (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
    _ = ∑ a : {a // a ∈ addressedActiveSet rows}, (g a.val) ^ 2 := h
    _ = _ := Finset.sum_coe_sort (addressedActiveSet rows) (fun a => (g a) ^ 2)

/-- Use the padded Gram determinant and a fixed loop over candidate rows. -/
noncomputable def paddedStationarityPolynomial (f : MvPolynomial σ R)
    (g : LiftedSignTest (Fin m) → MvPolynomial σ R)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) : MvPolynomial σ R :=
  (paddedGradientGram f g rows).det + activeRowSquares g rows

private theorem det_eq_of_instances {T K : Type*} [CommRing K]
    (A : Matrix T T K) (d₀ d₁ : DecidableEq T) (f₀ f₁ : Fintype T) :
    @Matrix.det T d₀ f₀ K _ A = @Matrix.det T d₁ f₁ K _ A := by
  rw [Subsingleton.elim d₀ d₁, Subsingleton.elim f₀ f₁]

/-- Duplicate and empty row addresses do not alter the stationarity polynomial. -/
theorem paddedStationarityPolynomial_eq (f : MvPolynomial σ R)
    (g : LiftedSignTest (Fin m) → MvPolynomial σ R)
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    paddedStationarityPolynomial f g rows = stationarityPolynomial f g (addressedActiveSet
      rows) := by
  unfold paddedStationarityPolynomial stationarityPolynomial
  apply congrArg₂ (· + ·)
  · refine (paddedGradientGram_det f g rows).trans ?_
    apply det_eq_of_instances
  · exact activeRowSquares_eq g rows

end PolynomialSystems
