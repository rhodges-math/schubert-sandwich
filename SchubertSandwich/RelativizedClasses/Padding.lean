import SchubertSandwich.RelativizedClasses.Counting
import SchubertSandwich.RelativizedClasses.DecisionBridge
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.Encodings.IntEncode
import Mathlib.Data.List.OfFn

/-!
# Zero padding for computable witness lengths

Requiring every surplus witness bit to be false gives each shorter witness exactly one extension.
This realizes polynomial-time computable witness formats inside the fixed-polynomial definition.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Accept a shorter witness prefix and require every surplus bit to be false. -/
def zeroPaddedVerifier (length : List Bool → ℕ) (verifier : Language) : Language :=
  {code | (pairSnd code).drop (length (pairFst code)) =
      List.replicate ((pairSnd code).length - length (pairFst code)) false ∧
    pair (pairFst code) ((pairSnd code).take (length (pairFst code))) ∈ verifier}

/-- Zero padding preserves the number of accepted witnesses exactly. -/
theorem witnessCount_zeroPadding (verifier : Language) (length : List Bool → ℕ)
    (x : List Bool) (extra : ℕ) :
    witnessCount verifier (length x) x =
      witnessCount (zeroPaddedVerifier length verifier) (length x + extra) x := by
  unfold witnessCount
  refine Finset.card_bij (fun witness _ => Fin.append witness (fun _ : Fin extra => false))
    ?_ ?_ ?_
  · intro witness hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have haccepted := (Finset.mem_filter.mp hw).2
    simpa [zeroPaddedVerifier, List.ofFn_fin_append] using haccepted
  · intro left _ right _ heq
    funext i
    have h := congrFun heq (i.castAdd extra)
    simpa only [Fin.append_left] using h
  · intro witness hw
    let left : Fin (length x) → Bool := fun i => witness (i.castAdd extra)
    let right : Fin extra → Bool := fun i => witness (i.natAdd (length x))
    have hsplit : Fin.append left right = witness := Fin.append_castAdd_natAdd
    have hlist : List.ofFn witness = List.ofFn left ++ List.ofFn right := by
      rw [← hsplit, List.ofFn_fin_append]
    have haccepted := (Finset.mem_filter.mp hw).2
    simp only [zeroPaddedVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair] at haccepted
    change (List.ofFn witness).drop (length x) =
        List.replicate ((List.ofFn witness).length - length x) false ∧
      pair x ((List.ofFn witness).take (length x)) ∈ verifier at haccepted
    have hrightList : List.ofFn right = List.replicate extra false := by
      simpa [hlist] using haccepted.1
    have hright : right = fun _ => false := by
      apply List.ofFn_injective
      simpa using hrightList
    refine ⟨left, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [hlist] using haccepted.2
    · change Fin.append left (fun _ : Fin extra => false) = witness
      rw [← hright]
      exact hsplit

/-- A computable prefix length and polynomial-time verifier give a polynomial-time padded test. -/
theorem zeroPaddedVerifier_mem_P {length : List Bool → ℕ} (hlength : UnaryFn length)
    {verifier : Language} (hverifier : verifier ∈ P) :
    zeroPaddedVerifier length verifier ∈ P := by
  have hprefix := hlength.comp pairFst_mem_FP
  have htake := take_mem_FP pairSnd_mem_FP hprefix
  have hdrop := drop_mem_FP pairSnd_mem_FP hprefix
  have hzeros := ((UnaryFn.length pairSnd_mem_FP).sub hprefix).replicate_mem_FP false
  have hsuffix := LinearProgramming.FPPred.eqString hdrop hzeros
  have haccept := (fpPred_of_mem_P hverifier).comp (mem_FP_pair pairFst_mem_FP htake)
  exact mem_P_of_fpPred ((hsuffix.and haccept).of_iff fun code => Iff.rfl)

/-- Counting a shorter polynomial-time computable witness format is a function in `SharpP`. -/
theorem mem_SharpP_of_unary_length {f : List Bool → ℕ} {length : List Bool → ℕ}
    (hlength : UnaryFn length) {verifier : Language} (hverifier : verifier ∈ P)
    (hcount : ∀ x, f x = witnessCount verifier (length x) x) : f ∈ SharpP := by
  obtain ⟨p, hp⟩ := unaryFn_polynomial_bound hlength
  refine ⟨p, zeroPaddedVerifier length verifier,
    zeroPaddedVerifier_mem_P hlength hverifier, fun x => ?_⟩
  rw [hcount x]
  simpa only [Nat.add_sub_of_le (hp x)] using
    witnessCount_zeroPadding verifier length x (p.eval x.length - length x)

end RelativizedClasses
