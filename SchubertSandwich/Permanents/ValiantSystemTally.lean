import SchubertSandwich.Permanents.ValiantSystemPermanent
import SchubertSandwich.Permanents.ValiantSystemForcing
import SchubertSandwich.Permanents.ValiantSelections

/-!
# One factor of two per XOR pair

Distinct marked targets let every newly forced row commute through the older attachments. Peeling
all gadgets therefore leaves the sum over one selected edge per pair, multiplied by two per gadget.
-/

namespace Permanents

open Finset

/-- The uniform XOR system counts all exclusive edge selections with the exact factor
`2^gadgets`. -/
theorem permanent_xorSystemMatrix (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ)
    (hsource : ∀ k < gadgets, ∀ port < 2, source k port < vertices)
    (htarget : ∀ k < gadgets, ∀ port < 2, target k port < vertices)
    (hinjective : Function.Injective (fun pair : Fin gadgets × Fin 2 =>
      target pair.1.val pair.2.val)) :
    Matrix.permanent (xorSystemMatrix vertices gadgets A source target) =
      (2 : ℤ) ^ gadgets * ∑ choice : Fin gadgets → Fin 2,
        Matrix.permanent (fun row column : Fin vertices =>
          selectedBaseEntries gadgets A source target choice row.val column.val) := by
  classical
  revert A hsource htarget hinjective
  induction gadgets with
  | zero =>
      intro A hsource htarget hinjective
      simp [xorSystemMatrix_zero, selectedBaseEntries]
  | succ gadgets ih =>
      intro A hsource htarget hinjective
      have hsourceOld : ∀ k < gadgets, ∀ port < 2, source k port < vertices :=
        fun k hk p hp => hsource k (by omega) p hp
      have htargetOld : ∀ k < gadgets, ∀ port < 2, target k port < vertices :=
        fun k hk p hp => htarget k (by omega) p hp
      have hinjectiveOld : Function.Injective (fun pair : Fin gadgets × Fin 2 =>
          target pair.1.val pair.2.val) := by
        intro first second heq
        have hp : ((first.1.castSucc, first.2) : Fin (gadgets + 1) × Fin 2) =
            (second.1.castSucc, second.2) := hinjective heq
        apply Prod.ext
        · apply Fin.ext
          exact congrArg (fun pair : Fin (gadgets + 1) × Fin 2 => pair.1.val) hp
        · exact congrArg (fun pair : Fin (gadgets + 1) × Fin 2 => pair.2) hp
      have hfresh (port : Fin 2) :
          ∀ k < gadgets, ∀ p < 2, target gadgets port.val ≠ target k p := by
        intro k hk p hp heq
        have hpair : ((Fin.last gadgets, port) : Fin (gadgets + 1) × Fin 2) =
            (⟨k, by omega⟩, ⟨p, hp⟩) := hinjective heq
        have hval := congrArg (fun pair : Fin (gadgets + 1) × Fin 2 => pair.1.val) hpair
        change gadgets = k at hval
        omega
      have hforce (port : Fin 2) := xorSystemMatrix_forceEdge vertices gadgets A source target
        (source gadgets port.val) (target gadgets port.val)
        (hsource gadgets (by omega) port.val port.isLt)
        (htarget gadgets (by omega) port.val port.isLt) (hfresh port)
      let first : ℕ → ℕ → ℤ := Function.update A (target gadgets 0)
        (fun column => if column = source gadgets 0 then 1 else 0)
      let second : ℕ → ℕ → ℤ := Function.update A (target gadgets 1)
        (fun column => if column = source gadgets 1 then 1 else 0)
      let firstSum : ℤ := ∑ choice : Fin gadgets → Fin 2,
        Matrix.permanent (fun row column : Fin vertices =>
          selectedBaseEntries gadgets first source target choice row.val column.val)
      let secondSum : ℤ := ∑ choice : Fin gadgets → Fin 2,
        Matrix.permanent (fun row column : Fin vertices =>
          selectedBaseEntries gadgets second source target choice row.val column.val)
      have hfirst : Matrix.permanent (xorSystemMatrix vertices gadgets first source target) =
          (2 : ℤ) ^ gadgets * firstSum := ih first hsourceOld htargetOld hinjectiveOld
      have hsecond : Matrix.permanent (xorSystemMatrix vertices gadgets second source target) =
          (2 : ℤ) ^ gadgets * secondSum := ih second hsourceOld htargetOld hinjectiveOld
      have hsum := sum_selectedBaseEntries gadgets A source target
        (fun B => Matrix.permanent (fun row column : Fin vertices => B row.val column.val))
      rw [Fin.sum_univ_two] at hsum
      have hstep := permanent_xorSystemMatrix_succ vertices gadgets A source target
        (fun p hp => hsource gadgets (by omega) p hp)
        (fun p hp => htarget gadgets (by omega) p hp)
      have hreplace := congrArg₂ (fun first second : ℤ => (2 : ℤ) * (first + second))
        ((congrArg Matrix.permanent (hforce 0).symm).trans hfirst)
        ((congrArg Matrix.permanent (hforce 1).symm).trans hsecond)
      have harithmetic : (2 : ℤ) * (2 ^ gadgets * firstSum + 2 ^ gadgets * secondSum) =
          (2 : ℤ) ^ (gadgets + 1) * (firstSum + secondSum) := by
        rw [pow_succ]
        ring
      exact (hstep.trans hreplace).trans
        (harithmetic.trans (congrArg (fun value : ℤ => 2 ^ (gadgets + 1) * value) hsum.symm))

end Permanents
