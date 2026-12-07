import SchubertSandwich.Permanents.ValiantGluingMinors
import SchubertSandwich.Permanents.ValiantPortContraction

/-!
# Exact XOR edge replacement

Each surviving port minor forces one external edge and contributes its external matching weight.
The attached XOR block therefore gives twice the sum of the two exclusive single-edge choices.
-/

namespace Permanents

/-- The first surviving minor forces the second external edge. -/
theorem xor_minor03_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) :
    Matrix.permanent (twoRowMinor (xorGluingMatrix A source target) 0 2) =
      Matrix.permanent (A.updateRow (target 1)
        (fun column => if column = source 1 then 1 else 0)) := by
  have hblock := xor_minor03_blocks A source target
  have hshape : (fun (row column : Fin 2) => if row = 0 ∧ column = 1 then (1 : ℤ) else 0) =
      !![0, 1; 0, 0] := by
    funext row column
    fin_cases row <;> fin_cases column <;> rfl
  have hcontract := permanent_forced_portBlock A source (target 1) 0
  rw [hshape] at hcontract
  calc
    _ = Matrix.permanent ((twoRowMinor (xorGluingMatrix A source target) 0 2).submatrix
        finSumFinEquiv finSumFinEquiv) :=
      (permanent_reindex _ finSumFinEquiv finSumFinEquiv).symm
    _ = _ := (congrArg Matrix.permanent hblock).trans hcontract

/-- The second surviving minor forces the first external edge. -/
theorem xor_minor12_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) :
    Matrix.permanent (twoRowMinor (xorGluingMatrix A source target) 1 1) =
      Matrix.permanent (A.updateRow (target 0)
        (fun column => if column = source 0 then 1 else 0)) := by
  have hblock := xor_minor12_blocks A source target
  have hshape : (fun (row column : Fin 2) => if row = 1 ∧ column = 1 then (1 : ℤ) else 0) =
      !![0, 0; 0, 1] := by
    funext row column
    fin_cases row <;> fin_cases column <;> rfl
  have hcontract := permanent_forced_portBlock A source (target 0) 1
  rw [hshape] at hcontract
  calc
    _ = Matrix.permanent ((twoRowMinor (xorGluingMatrix A source target) 1 1).submatrix
        finSumFinEquiv finSumFinEquiv) :=
      (permanent_reindex _ finSumFinEquiv finSumFinEquiv).symm
    _ = _ := (congrArg Matrix.permanent hblock).trans hcontract

/-- The four-vertex XOR attachment is twice the sum of the two forced external-edge counts. -/
theorem permanent_xorGluingMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) :
    Matrix.permanent (xorGluingMatrix A source target) = 2 *
      (Matrix.permanent (A.updateRow (target 0)
        (fun column => if column = source 0 then 1 else 0)) +
        Matrix.permanent (A.updateRow (target 1)
          (fun column => if column = source 1 then 1 else 0))) := by
  rw [xorGluingMatrix_bottom_reduction, xor_minor03_permanent, xor_minor12_permanent]
  exact congrArg (fun value : ℤ => 2 * value) (add_comm _ _)

end Permanents
