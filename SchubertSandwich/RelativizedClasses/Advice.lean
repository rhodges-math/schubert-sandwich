import SchubertSandwich.RelativizedClasses.SeedPadding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # One exact seed for every input of a fixed length -/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical BigOperators

/-- Failure fraction at most two to the negative input length minus one leaves a common seed. -/
theorem exists_common_seed (m k : ℕ) (good : (Fin m → Bool) → List Bool → Prop)
    (hfraction : ∀ x, 1 - ((2 : ℝ) ^ (m + 1))⁻¹ ≤ seedFraction k (good x)) :
    ∃ R : Fin k → Bool, ∀ x, good x (List.ofFn R) := by
  let seeds : Finset (Fin k → Bool) := Finset.univ
  let inputs : Finset (Fin m → Bool) := Finset.univ
  let bad := fun x => seeds.filter (fun R => ¬ good x (List.ofFn R))
  let failures := inputs.biUnion bad
  have hc : seeds.card = 2 ^ k := by simp [seeds]
  have hi : inputs.card = 2 ^ m := by simp [inputs]
  have hd : 0 < (2 : ℝ) ^ k := by positivity
  have hEach (x : Fin m → Bool) :
      ((bad x).card : ℝ) ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (m + 1))⁻¹ := by
    have hpair : ((seeds.filter (fun R => good x (List.ofFn R))).card : ℝ) +
        ((bad x).card : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not
        (s := seeds) (fun R => good x (List.ofFn R))).trans hc
    have hs := (le_div_iff₀ hd).mp (hfraction x)
    change (1 - ((2 : ℝ) ^ (m + 1))⁻¹) * (2 : ℝ) ^ k ≤
      ((seeds.filter (fun R => good x (List.ofFn R))).card : ℝ) at hs
    linarith only [hpair, hs]
  have hbound : (failures.card : ℝ) ≤ (2 : ℝ) ^ k / 2 := by
    calc
      _ ≤ ∑ x ∈ inputs, ((bad x).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := inputs) (t := bad))
      _ ≤ ∑ _x ∈ inputs, (2 : ℝ) ^ k * ((2 : ℝ) ^ (m + 1))⁻¹ :=
        Finset.sum_le_sum fun x _ => hEach x
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, hi, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        field_simp
  have hlt : failures.card < seeds.card := by
    rw [hc]
    exact_mod_cast hbound.trans_lt (by linarith only [hd] : (2 : ℝ) ^ k / 2 < (2 : ℝ) ^ k)
  obtain ⟨R, _, hR⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨R, fun x => ?_⟩
  by_contra hx
  exact hR (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hx⟩⟩)

/-- A common successful seed serves as polynomial advice for the counting verifier. -/
theorem mem_SharpPPoly_of_goodSeeds {f : List Bool → ℕ}
    {seedLength witnessLength : List Bool → ℕ} (hR : UnaryFn seedLength)
    (hZ : UnaryFn witnessLength) {verifier : Language} (hV : verifier ∈ P)
    {good : List Bool → List Bool → Prop}
    (hsuccess : ∀ x,
      1 - ((2 : ℝ) ^ (x.length + 1))⁻¹ ≤
        seedFraction (seedLength (accuracyPair x (x.length + 1))) (good x))
    (hcount : ∀ x seed, good x seed →
      countOnSeed verifier witnessLength (accuracyPair x (x.length + 1)) seed = f x) :
    f ∈ SharpPPoly ∧
      ∃ q : Polynomial ℕ, ∀ m : ℕ, ∃ seed : List Bool, seed.length = q.eval m ∧
        ∀ x : List Bool, x.length = m →
          good x (seed.take (seedLength (accuracyPair x (x.length + 1)))) := by
  let prepare := fun x : List Bool => accuracyPair x (x.length + 1)
  have hp : prepare ∈ FP := accuracyPair_mem_FP
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))
  obtain ⟨q, hq⟩ := unaryFn_polynomial_bound (hR.comp hp)
  obtain ⟨p, hpZ⟩ := unaryFn_polynomial_bound (hZ.comp hp)
  have hall (m : ℕ) : ∃ R : Fin (q.eval m) → Bool, ∀ w : Fin m → Bool,
      good (List.ofFn w) ((List.ofFn R).take (seedLength (prepare (List.ofFn w)))) := by
    apply exists_common_seed m (q.eval m) (fun w R =>
      good (List.ofFn w) (R.take (seedLength (prepare (List.ofFn w)))))
    intro w
    have hwidth : seedLength (prepare (List.ofFn w)) ≤ q.eval m := by
      simpa only [List.length_ofFn] using hq (List.ofFn w)
    rw [seedFraction_take hwidth (good (List.ofFn w))]
    simpa only [prepare, List.length_ofFn] using hsuccess (List.ofFn w)
  choose seed hseed using hall
  let advice := fun m => List.ofFn (seed m)
  let V := prefixSeedVerifier prepare seedLength verifier
  let L := fun z => witnessLength (prepare (pairFst z))
  have hVp : V ∈ P := prefixSeedVerifier_mem_P hp hR hV
  have hL : UnaryFn L := hZ.comp (mem_FP_comp pairFst_mem_FP hp)
  have hs (x : List Bool) :
      good x ((advice x.length).take (seedLength (prepare x))) := by
    simpa only [advice, List.ofFn_get] using hseed x.length x.get
  refine ⟨?_, q, fun m => ⟨advice m, List.length_ofFn, ?_⟩⟩
  · refine ⟨p, q, advice, zeroPaddedVerifier L V, zeroPaddedVerifier_mem_P hL hVp,
      fun _ => List.length_ofFn.le, ?_⟩
    intro x
    let a := advice x.length
    have he := hcount x (a.take (seedLength (prepare x))) (hs x)
    have hpad := witnessCount_zeroPadding V L (pair x a)
      (p.eval x.length - witnessLength (prepare x))
    have hlen : L (pair x a) = witnessLength (prepare x) := by simp only [L, pairFst_pair]
    rw [hlen, Nat.add_sub_of_le (hpZ x)] at hpad
    calc
      _ = countOnSeed verifier witnessLength (prepare x) (a.take (seedLength (prepare x))) :=
        he.symm
      _ = witnessCount V (witnessLength (prepare x)) (pair x a) :=
        (witnessCount_prefixSeed prepare seedLength verifier _ x a).symm
      _ = _ := hpad
  · intro x hlen
    subst m
    exact hs x

end RelativizedClasses
