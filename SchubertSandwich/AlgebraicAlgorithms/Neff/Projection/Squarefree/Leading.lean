import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.DegreeMask
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.MaskedBankGather

/-! # Read a leading coefficient word without inspecting unused coefficient slots -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Keep the original coefficient words beside their one-hot degree flags. -/
abbrev squarefreeLeadingWordFrame (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let S := parallelDegreeMask q
  (bitSource (n * n)).routeInto (S.carryAlong (n * n))
    (S.carryRoute AddressedGate.copy AddressedGate.copy)

/-- Select the leading coefficient's signed modular word. -/
abbrev squarefreeLeadingWordSchedule (q : ℕ) : LayerSchedule :=
  (squarefreeLeadingWordFrame q).routeInto (maskedBankSchedule q (2 ^ q))
    (maskedBankGatherRoute q id (fun j bit => (parallelDegreeMask q).width + j * 2 ^ q + bit))

/-- The signed-capacity assumption makes the leading degree mask exact. -/
theorem squarefreeLeadingWordSchedule_eval {q : ℕ} {p : ℤ[X]} (hp : p ≠ 0)
    (hfit : signedWordFits (2 ^ q) p.leadingCoeff) (hd : p.natDegree < 2 ^ q)
    (bit : Fin (2 ^ q)) :
    (squarefreeLeadingWordSchedule q).circuit.eval (polynomialPrefixBits (p.map (Int.castRingHom
      (Word q)))) bit =
      modularBit (p.leadingCoeff : Word q) bit := by
  let S := parallelDegreeMask q
  let F := squarefreeLeadingWordFrame q
  let B := bitSource (2 ^ q * 2 ^ q)
  let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  let j : Fin (2 ^ q) := ⟨p.natDegree, hd⟩
  have frame := B.routeCarryAlong_contents S (2 ^ q * 2 ^ q) AddressedGate.copy AddressedGate.copy
    input
  change F.contents input F.depth = _ at frame
  have load : (fun i : Fin (2 ^ q * 2 ^ q) => (AddressedGate.copy i.val).eval (B.contents input 0))
    = input :=
    funext (bitSource_contents input)
  rw [load] at frame
  have flag (k : Fin (2 ^ q)) : F.contents input F.depth k.val = true ↔ k = j := by
    rw [frame, S.carryAlong_core _ _ (k.isLt.trans_le S.resultCount_le), ← S.eval_eq_contents
      input k,
      parallelIntegerDegreeMask_eval hp hfit hd, decide_eq_true_eq]
    change k.val = j.val ↔ k = j
    exact Fin.ext_iff.symm
  rw [LayerSchedule.eval_eq_contents]
  change (F.routeInto _ _).contents input (F.routeInto _ _).depth bit.val = _
  rw [maskedBankGather_single (source := F) input id (fun k b => S.width + k * 2 ^ q + b) j
    flag bit,
    frame]
  let k := polynomialPrefixAddress j bit
  have e : S.width + j.val * 2 ^ q + bit.val = S.width + k.val := by
    change S.width + j.val * 2 ^ q + bit.val = S.width + (j.val * 2 ^ q + bit.val)
    omega
  rw [e, S.carryAlong_retained input input le_rfl k]
  change polynomialPrefixBits (p.map (Int.castRingHom (Word q))) (polynomialPrefixAddress j bit) = _
  rw [polynomialPrefixBits_at, coeff_map, show j.val = p.natDegree from rfl, coeff_natDegree]
  rfl

/-- Reading the selected word needs only fixed-stride addresses. -/
theorem squarefreeLeadingWordDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => squarefreeLeadingWordSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let a := n.mul n
  let S := parallelDegreeMaskDirectory hq
  have F : LayerDirectory (fun x => squarefreeLeadingWordFrame (q x)) := by
    apply (LayerDirectory.source a).routeCarryAlong S a
    · intro shape layer wire hf hl hw
      exact .copy hw
    · intro shape layer wire hf hl hw
      exact .copy hw
  apply maskedBankGatherDirectory F hq n
  · intro shape slot hf hj
    exact hj
  · intro shape slot bit hf hj hb
    exact ((S.width.comp hf).add (hj.mul (n.comp hf))).add hb

end RelativizedClasses
