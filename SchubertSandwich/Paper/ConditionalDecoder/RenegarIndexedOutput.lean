import SchubertSandwich.AlgebraicAlgorithms.Renegar.Uniformity
import SchubertSandwich.RelativizedClasses.IndexedReadout

/-! # Read a single bit of an eliminated formula in space polynomial in the shape -/

namespace Schubert

open Complexity PolynomialSystems RelativizedClasses

private theorem parallelAddress_budget (c : ParallelBitCircuit) (shapeSize R : ℕ)
    (hd : c.depth ≤ R) (hw : c.width ≤ 2 ^ R) :
    (c.depth + 1) * c.addressSpace shapeSize ≤ (R + 1) * (shapeSize + 2 * R + 2) := by
  have hds : c.depth.size ≤ R := (Nat.size_le_size hd).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hws : c.width.size ≤ R + 1 := (Nat.size_le_size hw).trans_eq Nat.size_pow
  exact Nat.mul_le_mul (Nat.add_le_add_right hd 1) (by
    unfold ParallelBitCircuit.addressSpace; omega)

/-- Convert the indexed evaluation of a padded output word into the matching machine read. -/
theorem indexedOutputWord_readWithin {k : ℕ} (machine : TM k)
    (circuit : ParallelBitCircuit) (shape source result : List Bool) (R constant power : ℕ)
    (hd : circuit.depth ≤ R) (hw : circuit.width ≤ 2 ^ R)
    (run : ∀ bits : Fin circuit.literalCount → Bool, ∀ j : Fin circuit.resultCount,
      DecidesBitWithin machine (indexedReadRequest shape j.val (List.ofFn bits))
        (circuit.eval bits j) (constant * readoutWorkspaceScale circuit shape ^ power))
    (fit : source.length = circuit.literalCount)
    (code : List.ofFn (fun i => circuit.eval (fun j => source.get (Fin.cast fit.symm j)) i) =
      result) (i : Fin result.length) :
    DecidesBitWithin machine (indexedReadRequest shape i.val source) (result.get i)
      (constant * ((R + 1) * (shape.length + 2 * R + 2)) ^ power) := by
  let bits (j : Fin circuit.literalCount) := source.get (Fin.cast fit.symm j)
  have hbcode : List.ofFn bits = source := by
    refine List.ext_getElem (by simpa only [List.length_ofFn] using fit.symm) (fun i _ _ => ?_)
    rw [List.getElem_ofFn]
    rfl
  have hres : circuit.resultCount = result.length := by
    simpa only [List.length_ofFn] using congrArg List.length code
  let j : Fin circuit.resultCount := Fin.cast hres.symm i
  have hi : i.val < circuit.resultCount := j.isLt
  have hval : circuit.eval bits j = result.get i := by
    have h := congrArg (fun word : List Bool => word[i.val]?) code
    rw [List.getElem?_ofFn, dite_eq_left hi, List.getElem?_eq_getElem i.isLt] at h
    exact Option.some.inj h
  have reads := run bits j
  have request : indexedReadRequest shape j.val (List.ofFn bits) =
      indexedReadRequest shape i.val source := by rw [hbcode]; rfl
  rw [request, hval] at reads
  have space := Nat.mul_le_mul_left constant
    (Nat.pow_le_pow_left (parallelAddress_budget circuit shape.length R hd hw) power)
  exact ⟨fun c visit => decisionWindow_mono (reads.1 c visit) space, reads.2⟩

end Schubert
