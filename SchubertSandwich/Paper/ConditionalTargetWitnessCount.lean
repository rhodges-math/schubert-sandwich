import SchubertSandwich.Paper.ConditionalShiftWitnessSpec
import SchubertSandwich.Paper.ConditionalRegularPersistence
import SchubertSandwich.RelativizedClasses.Padding

/-! # Exact positive-branch counting with polynomial witness length -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence RelativizedClasses SchubertIntersections
open scoped Classical

/-- The function counts all and only accepting strings at the verifier's prescribed length. -/
def shiftedTargetVerifierCount (query : List Bool) : ℕ :=
  witnessCount {code | shiftedTargetVerifier code} (shiftedTargetVerifierLength query) query

/-- Padding the input-dependent witness length with forced zeros gives a SharpP function. -/
theorem shiftedTargetVerifierCount_mem_SharpP : shiftedTargetVerifierCount ∈ SharpP :=
  mem_SharpP_of_unary_length shiftedTargetVerifierLength_unary
    (mem_P_of_fpPred shiftedTargetVerifier_fpPred) (fun _ => rfl)

private theorem fixedLengthWitness_card (accept : List Bool → Prop) (m : ℕ)
    (hlen : ∀ bits, accept bits → bits.length = m) :
    ((Finset.univ : Finset (Fin m → Bool)).filter fun bits => accept (List.ofFn bits)).card =
      Nat.card {bits // accept bits} := by
  let Words := {bits // accept bits}
  let S := (Finset.univ : Finset (Fin m → Bool)).filter fun bits => accept (List.ofFn bits)
  let f (bits : S) : Words := ⟨List.ofFn bits.val, (Finset.mem_filter.mp bits.property).2⟩
  have hi : Function.Injective f := fun a b h =>
    Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro code
    have hlength := hlen code.val code.property
    let bits (i : Fin m) : Bool := code.val.get ⟨i.val, hlength.symm ▸ i.isLt⟩
    have hw : List.ofFn bits = code.val := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, hlength]
      · intro i _ _
        simp [bits]
    have hm : bits ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hw]; exact code.property⟩
    exact ⟨⟨bits, hm⟩, Subtype.ext hw⟩
  have he : Nat.card S = Nat.card Words := Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  change S.card = Nat.card Words
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe S)).symm.trans he

attribute [local irreducible] shiftedTargetVerifier shiftedTargetVerifierLength

private theorem shiftedTargetVerifierCount_eq_card (query : List Bool) :
    shiftedTargetVerifierCount query =
      Nat.card {bits // shiftedTargetVerifier (pair query bits)} := by
  unfold shiftedTargetVerifierCount witnessCount
  exact fixedLengthWitness_card (fun bits => shiftedTargetVerifier (pair query bits)) _
    (fun bits h => shiftedTargetVerifier_length (query := query) (bits := bits) h)

/-- Equation (6.9) identifies the accepting witness count, positive fiber count,
and Schubert coefficient at a separated target. -/
theorem shiftedTargetVerifierCount_eq_schubert
    (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
    (hn : 2 ≤ inputDimension z) (p : TargetDyadicPair (coordinateDimension (inputDimension z)))
    (ht : p.center ∈ targetBox (inputDimension z)) (hτ : 0 < p.radius) (hτ₁ : p.radius ≤ 1)
    (havoid : ¬ NearPolarExceptional (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb) p.radius p.center) :
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let fiber := evImDistanceFiber u v w p.center
    shiftedTargetVerifierCount (pair z p.code) = Nat.card fiber ∧
      Nat.card fiber = schubertCoefficient u v w := by
  constructor
  · rw [shiftedTargetVerifierCount_eq_card]
    exact Nat.card_congr (shiftedTargetWitnessEquiv z hz hb p hn ht hτ hτ₁ havoid)
  · exact (evIm_regularFiber_count z hz hb hn hτ ht havoid).2

end Sandwich
