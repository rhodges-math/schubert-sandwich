import SchubertSandwich.RangeAvoidance.UniformIteration
import SchubertSandwich.Encodings.IntEncode

/-!
# Polynomial-time transition compatibility

Checking one normalized transition requires equality of its state prefix and emitted bit. Both
checks are deterministic polynomial-time operations on the original uniform program output.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- Equality of two effective fixed-width words is polynomial-time equality of their bitstrings. -/
theorem word_eq_fpPred {width : List Bool → ℕ} {left right : List Bool → List Bool}
    (hleft : left ∈ FP) (hright : right ∈ FP)
    (hlenLeft : ∀ z, (left z).length = width z)
    (hlenRight : ∀ z, (right z).length = width z) :
    FPPred fun z => (⟨left z, hlenLeft z⟩ : List.Vector Bool (width z)) =
      ⟨right z, hlenRight z⟩ := by
  apply (LinearProgramming.FPPred.eqString hleft hright).of_iff
  intro z
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun word : List.Vector Bool (width z) => word.val) h

/-- Compatibility of one candidate with a requested state and bit is uniform polynomial-time. -/
theorem uniformTransition_eq_fpPred {C input source target : List Bool → List Bool}
    {m : List Bool → ℕ} {bit : List Bool → Bool}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hsource : source ∈ FP)
    (htarget : target ∈ FP) (hbit : (fun z => [bit z]) ∈ FP)
    (hsourceLength : ∀ z, (source z).length = m (input z))
    (htargetLength : ∀ z, (target z).length = m (input z)) :
    FPPred fun z => uniformTransition C m (input z) ⟨source z, hsourceLength z⟩ =
      (⟨target z, htargetLength z⟩, bit z) := by
  have houtput := mem_FP_comp (mem_FP_pair hinput hsource) hC
  have hwidth := hm.comp hinput
  have hprefix := LinearProgramming.FPPred.eqString (fitTo_mem_FP hwidth houtput) htarget
  have hlast := LinearProgramming.FPPred.eqString (getBit_mem_FP houtput hwidth) hbit
  apply (hprefix.and hlast).of_iff
  intro z
  change (fitTo (m (input z)) (C (pair (input z) (source z))) = target z ∧
    [(C (pair (input z) (source z)))[m (input z)]?.getD false] = [bit z]) ↔ _
  simp only [List.cons.injEq, and_true]
  constructor
  · rintro ⟨hstate, hvalue⟩
    exact Prod.ext (Subtype.ext hstate) hvalue
  · intro h
    have hstate := congrArg
      (fun output : List.Vector Bool (m (input z)) × Bool => output.1.val) h
    have hvalue := congrArg Prod.snd h
    exact ⟨hstate, hvalue⟩

end RangeAvoidance
