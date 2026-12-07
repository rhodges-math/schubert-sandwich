import SchubertSandwich.Paper.ConditionalBox.NumeratorCoordinates
import SchubertSandwich.Paper.ConditionalBox.NumeratorDiagonal
import SchubertSandwich.Paper.ConditionalBox.NumeratorWords

/-! # Polynomial numerator factors in the source order of the incidence map -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- A lifted polar word uses one radius and one angle coordinate per occurrence. -/
def targetBoxLiftedWordNumerator {n : ℕ} (negative : Fin d[n] → Bool)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (word : List (Fin (n - 1))) (o : Fin word.length ↪ Fin (schubertWords u v w).size) :
    let W := schubertWords u v w
    let e := (rotationCoordinateEmbedding W o).trans (targetBoxSourceEmbedding u v w bal)
    let src x := schubertSourceReindex u v w bal (targetBoxLift negative x)
    BoxMatrixNumerator (Finset.univ.map e) (fun x =>
      polarDiskWord word (fun i => src x (sourceIndexEquiv W (.inl (o i))))
        (fun i => src x (sourceIndexEquiv W (.inr (.inl (o i)))))) := by
  intro W e src
  have hr (x : Fin d[n] → ℝ) (i : Fin word.length) :
      src x (sourceIndexEquiv W (.inl (o i))) = x (e (.inl i)) :=
    targetBoxLift_source_radius u v w bal negative x (o i)
  have hθ (x : Fin d[n] → ℝ) (i : Fin word.length) :
      src x (sourceIndexEquiv W (.inr (.inl (o i)))) =
        rationalSemicircleAngle (negative (e (.inr i))) (x (e (.inr i))) :=
    targetBoxLift_source_angle u v w bal negative x (.inl (o i))
  simpa only [hr, hθ] using targetBoxWordNumerator negative word e

/-- A lifted phase factor uses only the selected terminal angle block. -/
def targetBoxLiftedPhaseNumerator {n : ℕ} (negative : Fin d[n] → Bool)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (φ : Fin n ↪ Fin (schubertWords u v w).dimension)
    (hφ : ∀ i, ∃ j, φ i = sourceIndexEquiv (schubertWords u v w) (.inr j)) :
    let e := φ.trans (targetBoxSourceEmbedding u v w bal)
    let src x := schubertSourceReindex u v w bal (targetBoxLift negative x)
    BoxMatrixNumerator (Finset.univ.map e) (fun x => phaseDiagonal (fun i => src x (φ i))) := by
  intro e src
  have hθ (x : Fin d[n] → ℝ) (i : Fin n) :
      src x (φ i) = rationalSemicircleAngle (negative (e i)) (x (e i)) := by
    obtain ⟨j, hj⟩ := hφ i
    have he : e i = targetBoxSourceEmbedding u v w bal
        (sourceIndexEquiv (schubertWords u v w) (.inr j)) :=
      congrArg (targetBoxSourceEmbedding u v w bal) hj
    rw [hj, he]
    exact targetBoxLift_source_angle u v w bal negative x j
  simpa only [hθ] using targetBoxPhaseDiagonalNumerator negative e

end Sandwich
