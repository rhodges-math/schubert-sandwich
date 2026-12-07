import SchubertSandwich.Paper.ConditionalTargetWitnessCount
import SchubertSandwich.Paper.ConditionalTargetSelection
import SchubertSandwich.RelativizedClasses.SharpPPrecomposition

/-! # The finite-rank extension and parsimonious reduction -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses CompactIncidence SchubertIntersections

private theorem selectedTargetCount_eq_schubert (code : List Bool)
    (hv : PaperTripleValid code) (hb : inputIsBalanced (paperTripleToInternal code))
    (hn : 2 ≤ paperRank code)
    (p : TargetDyadicPair (coordinateDimension (inputDimension (paperTripleToInternal code))))
    (ht : p.center ∈ targetBox (inputDimension (paperTripleToInternal code)))
    (hτ : 0 < p.radius) (hτ₁ : p.radius ≤ 1)
    (havoid : ∀ (u v w : Equiv.Perm (Fin (inputDimension (paperTripleToInternal code))))
      (bal : Schubert.FinPermutation.length w =
        Schubert.FinPermutation.length u + Schubert.FinPermutation.length v),
      ¬ NearPolarExceptional u v w bal p.radius p.center) :
    shiftedTargetVerifierCount (pair (paperTripleToInternal code) p.code) = schubert code := by
  let z := paperTripleToInternal code
  let n := inputDimension z
  let hz := validPermutationTriple_translation hv
  have hrank : n = paperRank code := inputDimension_translation hv
  have hn₂ : 2 ≤ n := hrank.symm ▸ hn
  let u := inputPermutation 0 z hz
  let v := inputPermutation 1 z hz
  let w := inputPermutation 2 z hz
  let bal := (inputIsBalanced_iff z hz).mp hb
  have hcount := shiftedTargetVerifierCount_eq_schubert z hz hb hn₂ p ht hτ hτ₁ (havoid u v w bal)
  exact hcount.1.trans (hcount.2.trans (schubert_of_translated hz).symm)

private def regularTargetCode (select : List Bool → List Bool) (code : List Bool) : List Bool :=
  pair (paperTripleToInternal code) (select (unaryList (paperRank code)))

private theorem regularTargetCode_mem_FP {select : List Bool → List Bool} (hFP : select ∈ FP) :
    regularTargetCode select ∈ FP := by
  have hrank : (fun z => unaryList (paperRank z)) ∈ FP := (paperRank_unary id_mem_FP).mem_FP
  have hselect : (fun z => select (unaryList (paperRank z))) ∈ FP := mem_FP_comp hrank hFP
  exact mem_FP_pair paperTripleToInternal_mem_FP hselect

private def SelectsRegularTargets (select : List Bool → List Bool) (cutoff : ℕ) : Prop :=
  ∀ n ≥ cutoff, ∃ p : TargetDyadicPair (coordinateDimension n),
      select (unaryList n) = p.code ∧ p.center ∈ targetBox n ∧ 0 < p.radius ∧ p.radius ≤ 1 ∧
      ∀ (u v w : Equiv.Perm (Fin n))
        (bal : Schubert.FinPermutation.length w =
          Schubert.FinPermutation.length u + Schubert.FinPermutation.length v),
        ¬ NearPolarExceptional u v w bal p.radius p.center

private theorem regularTargetCode_count {select : List Bool → List Bool} {cutoff : ℕ}
    (hselect : SelectsRegularTargets select cutoff)
    (code : List Bool) (hv : PaperTripleValid code)
    (hb : inputIsBalanced (paperTripleToInternal code))
    (hn : max 2 cutoff ≤ paperRank code) :
    (shiftedTargetVerifierCount ∘ regularTargetCode select) code = schubert code := by
  let n := inputDimension (paperTripleToInternal code)
  have hrank : n = paperRank code := inputDimension_translation hv
  have hnC : cutoff ≤ n := hrank.symm ▸ (le_max_right 2 cutoff).trans hn
  obtain ⟨p, he, ht, hτ, hτ₁, havoid⟩ := hselect n hnC
  have hq' : regularTargetCode select code = pair (paperTripleToInternal code) p.code := by
    unfold regularTargetCode
    rw [← hrank, he]
  have hCount := selectedTargetCount_eq_schubert code hv hb ((le_max_left 2 cutoff).trans hn)
    p ht hτ hτ₁ havoid
  have happly : (shiftedTargetVerifierCount ∘ regularTargetCode select) code =
      shiftedTargetVerifierCount (regularTargetCode select code) := Function.comp_apply
  exact happly.trans ((congrArg shiftedTargetVerifierCount hq').trans hCount)

private theorem composedVerifier_mem_SharpP (select : List Bool → List Bool) (hFP : select ∈ FP) :
    (shiftedTargetVerifierCount ∘ regularTargetCode select) ∈ SharpP := by
  have hInput : regularTargetCode select ∈ FP := regularTargetCode_mem_FP hFP
  exact @mem_SharpP_precomp shiftedTargetVerifierCount shiftedTargetVerifierCount_mem_SharpP
    (regularTargetCode select) hInput

private theorem schubert_mem_SharpP_of_selector (select : List Bool → List Bool) (cutoff : ℕ)
    (hFP : select ∈ FP) (hselect : SelectsRegularTargets select cutoff) : schubert ∈ SharpP := by
  have hLarge : ∀ code, PaperTripleValid code → inputIsBalanced (paperTripleToInternal code) →
      max 2 cutoff ≤ paperRank code →
        (shiftedTargetVerifierCount ∘ regularTargetCode select) code = schubert code :=
    @regularTargetCode_count select cutoff hselect
  have hCount : (shiftedTargetVerifierCount ∘ regularTargetCode select) ∈ SharpP :=
    composedVerifier_mem_SharpP select hFP
  exact @schubert_mem_SharpP_of_large_balanced (max 2 cutoff)
    (shiftedTargetVerifierCount ∘ regularTargetCode select) hCount hLarge

/-- The selector, exact shifted verifier and finite-rank extension give all
three conclusions of the conditional counting theorem. -/
theorem zimandSchubertConclusion_of_targets (hselect : HasUniformRegularTargets) :
    ZimandSchubertConclusion := by
  obtain ⟨select, cutoff, hFP, chosen⟩ := hselect
  have hexact : SelectsRegularTargets select (max 2 cutoff) := by
    intro n hn
    obtain ⟨p, hcode, hbox, hτ, hτ₁, hsep⟩ := chosen n ((le_max_left 2 cutoff).trans hn)
    exact ⟨p, hcode, hbox, hτ, hτ₁, hsep ((le_max_right 2 cutoff).trans hn)⟩
  exact zimandSchubertConclusion_of_mem
    (schubert_mem_SharpP_of_selector select (max 2 cutoff) hFP hexact)

end Sandwich
