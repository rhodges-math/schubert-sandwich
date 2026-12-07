import SchubertSandwich.Permanents.CountingCookLevinVerifier
import SchubertSandwich.Permanents.CountingCookLevinFibers
import SchubertSandwich.RelativizedClasses.Counting

/-!
# Parsimonious correspondence for free witness tableaux

The complete finite satisfying assignments correspond bijectively to accepted fixed-width
witnesses. The inverse uses the deterministic trace, including every inactive slot and choice bit.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open scoped Classical

/-- The free-tableau assignment type is equivalent to the original accepted witness type. -/
def freeWitnessEquiv (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (fixedPrefix : List Bool) (width : ℕ) :
    FiniteSatisfyingAssignment
      (cookLevinWitnessVariables (Fintype.card machine.Q) budget fixedPrefix width)
      (freeTableauCNF machine.toNTM (cookLevinSteps budget fixedPrefix width)
        fixedPrefix width) ≃
      {witness : Fin width → Bool // fixedPrefix ++ List.ofFn witness ∈ verifier} :=
  Equiv.ofBijective
    (fun record => ⟨tableauWitness machine.toNTM (cookLevinSteps budget fixedPrefix width)
      fixedPrefix width (List.ofFn record.val),
      freeWitness_mem_verifier machine budget hverifier fixedPrefix width _ record.property⟩)
    (by
      constructor
      · intro first second hsame
        exact freeWitness_injective machine.toNTM _ fixedPrefix width
          (congrArg Subtype.val hsame)
      · intro witness
        refine ⟨⟨flatTraceBits machine.toNTM (fixedPrefix ++ List.ofFn witness.val)
          (cookLevinSteps budget fixedPrefix width) (cookLevinPositions budget fixedPrefix width),
          verifierWitness_satisfies_free machine budget hverifier fixedPrefix width
            witness.val witness.property⟩, ?_⟩
        apply Subtype.ext
        exact verifierWitness_recovers machine budget hverifier fixedPrefix width
          witness.val witness.property)

/-- The free formula counts each accepted witness once, with the exact finite tableau width. -/
theorem freeTableau_count (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (fixedPrefix : List Bool) (width : ℕ) :
    countCNF (cookLevinWitnessVariables (Fintype.card machine.Q) budget fixedPrefix width)
      (freeTableauCNF machine.toNTM (cookLevinSteps budget fixedPrefix width) fixedPrefix width) =
      Fintype.card {witness : Fin width → Bool //
        fixedPrefix ++ List.ofFn witness ∈ verifier} :=
  Fintype.card_congr (freeWitnessEquiv machine budget hverifier fixedPrefix width)

/-- With the paired-input prefix, the formula count is the machine-defined witness count. -/
theorem freeTableau_count_witnessCount (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (input : List Bool) (width : ℕ) :
    countCNF (cookLevinWitnessVariables (Fintype.card machine.Q) budget (delimit input) width)
      (freeTableauCNF machine.toNTM (cookLevinSteps budget (delimit input) width)
        (delimit input) width) = RelativizedClasses.witnessCount verifier width input := by
  rw [freeTableau_count machine budget hverifier, Fintype.card_subtype]
  rfl

end Permanents
