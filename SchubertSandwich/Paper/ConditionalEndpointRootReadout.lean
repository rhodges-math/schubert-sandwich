import SchubertSandwich.Paper.ConditionalEndpointRootCircuit

/-! # Indexed evaluation of the endpoint approximation circuit -/

namespace Sandwich

open Complexity RelativizedClasses

/-- The magnitude circuit has a workspace scale polynomial in the canonical parameter size. -/
theorem endpointRootSchedule_resources (root : NeffRealRootCircuit) :
    ∃ coefficient power : ℕ, 0 < coefficient ∧
      ∀ (data : RootApproximationData) (index : Fin data.degree),
        let shape := endpointRootCircuitShape data index
        readoutWorkspaceScale (endpointRootSchedule root shape).circuit shape ≤
          coefficient * data.parameterSize ^ power := by
  let directory := endpointRootSchedule_directory root
  have addr : UnaryFn (fun shape => (endpointRootSchedule root shape).circuit.addressSpace
      shape.length) := by
    exact (((UnaryFn.const 1).add (UnaryFn.length id_mem_FP)).add
      directory.depth.size_unary).add directory.width.size_unary
  obtain ⟨A, hA⟩ := unaryFn_polynomial_bound addr
  obtain ⟨a, ap, ha, aBound⟩ := registerPolynomial_bound A 11
  refine ⟨(root.coefficient + 2) * a, root.power + ap, Nat.mul_pos (by omega) ha, ?_⟩
  intro data index shape
  let p := data.parameterSize
  have positive : 1 ≤ p := by unfold p RootApproximationData.parameterSize; omega
  have hshape : shape.length ≤ 11 * p := by
    have primary := data.shape_length_le
    have indexSize : index.val.bits.length ≤ data.degree.size := by
      calc
        _ = index.val.size := Nat.size_eq_bits_len index.val
        _ ≤ _ := Nat.size_le_size index.isLt.le
    simp only [shape, endpointRootCircuitShape, pair_length]
    unfold p at *
    have h := show data.degree.size ≤ data.parameterSize by
      unfold RootApproximationData.parameterSize
      omega
    omega
  have hd₀ : (root.schedule data.shape).depth ≤ root.coefficient * p ^ root.power :=
    (le_max_left _ _).trans (root.resources data)
  have one : 1 ≤ p ^ root.power := Nat.one_le_pow _ _ positive
  have aFit := (hA shape).trans (aBound p positive shape.length hshape)
  have depth : (endpointRootSchedule root shape).depth + 1 ≤ (root.coefficient + 2) *
      p ^ root.power := by
    rw [Nat.add_mul]
    change (root.schedule (pairFst shape)).depth + (1 + 0) + 1 ≤ _
    rw [show pairFst shape = data.shape from pairFst_pair _ _]
    omega
  unfold readoutWorkspaceScale
  exact (Nat.mul_le_mul depth aFit).trans_eq (by rw [pow_add]; ac_rfl)

end Sandwich
