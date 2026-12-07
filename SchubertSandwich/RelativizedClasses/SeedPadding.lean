import SchubertSandwich.RelativizedClasses.Padding
import SchubertSandwich.RelativizedClasses.Randomized
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Polynomial padding of randomized counting verifiers -/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Pair an input with its unary accuracy request. -/
def accuracyPair (x : List Bool) (s : ℕ) : List Bool :=
  pair x (List.replicate s true)

/-- Pairing an input with a computable unary accuracy is polynomial-time. -/
theorem accuracyPair_mem_FP {S : List Bool → ℕ} (hS : UnaryFn S) :
    (fun x => accuracyPair x (S x)) ∈ FP :=
  mem_FP_pair id_mem_FP (hS.replicate_mem_FP true)

/-- A counting verifier's value at the requested input and seed. -/
def countOnSeed (verifier : Language) (witnessLength : List Bool → ℕ)
    (input seed : List Bool) : ℕ :=
  witnessCount verifier (witnessLength input) (pair input seed)

/-- The fraction of seeds on which a test holds. -/
def seedFraction (m : ℕ) (good : List Bool → Prop) : ℝ :=
  (((Finset.univ : Finset (Fin m → Bool)).filter
    (fun R => good (List.ofFn R))).card : ℝ) / 2 ^ m

/-- Every length-`m` seed has exactly two to the number of extra bits many extensions. -/
theorem seedExtensions_card (m extra : ℕ) (R : Fin m → Bool) :
    ((Finset.univ : Finset (Fin (m + extra) → Bool)).filter
      (fun T => (List.ofFn T).take m = List.ofFn R)).card = 2 ^ extra := by
  let tails : Finset (Fin extra → Bool) := Finset.univ
  let extensions := (Finset.univ : Finset (Fin (m + extra) → Bool)).filter
    (fun T => (List.ofFn T).take m = List.ofFn R)
  have hcard : tails.card = extensions.card := by
    refine Finset.card_bij (fun B _ => Fin.append R B) ?_ ?_ ?_
    · intro B _
      simp [extensions, List.ofFn_fin_append]
    · intro B _ C _ h
      let e := Fin.appendEquiv (α := Bool) m extra
      have heq : e (R, B) = e (R, C) := h
      exact congrArg Prod.snd (e.injective heq)
    · intro T hT
      let split := (Fin.appendEquiv (α := Bool) m extra).symm T
      have hs : Fin.append split.1 split.2 = T := (Fin.appendEquiv m extra).apply_symm_apply T
      have hp := (Finset.mem_filter.mp hT).2
      rw [← hs, List.ofFn_fin_append] at hp
      have hR : split.1 = R := List.ofFn_injective (by simpa using hp)
      exact ⟨split.2, Finset.mem_univ _, hR ▸ hs⟩
  rw [← show tails.card = _ from hcard]
  simp [tails]

/-- Dropping extra seed bits preserves the successful fraction. -/
theorem seedFraction_take {m k : ℕ} (hmk : m ≤ k) (good : List Bool → Prop) :
    seedFraction k (fun seed => good (seed.take m)) = seedFraction m good := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmk
  let short := (Finset.univ : Finset (Fin m → Bool)).filter (fun R => good (List.ofFn R))
  let surplus := (Finset.univ : Finset (Fin e → Bool))
  let long := (Finset.univ : Finset (Fin (m + e) → Bool)).filter
    (fun R => good ((List.ofFn R).take m))
  have hcard : (short ×ˢ surplus).card = long.card := by
    refine Finset.card_bij (fun R _ => Fin.append R.1 R.2) ?_ ?_ ?_
    · intro R hR
      have hgood := (Finset.mem_filter.mp (Finset.mem_product.mp hR).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [List.ofFn_fin_append] using hgood⟩
    · intro R _ T _ h
      exact (Fin.appendEquiv m e).injective h
    · intro R hR
      let split := (Fin.appendEquiv (α := Bool) m e).symm R
      have hs : Fin.append split.1 split.2 = R := (Fin.appendEquiv m e).apply_symm_apply R
      have hgood := (Finset.mem_filter.mp hR).2
      have hh : split.1 ∈ short := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hs, List.ofFn_fin_append] at hgood
        simpa using hgood
      exact ⟨split, Finset.mem_product.mpr ⟨hh, Finset.mem_univ _⟩, hs⟩
  unfold seedFraction
  change (long.card : ℝ) / 2 ^ (m + e) = (short.card : ℝ) / 2 ^ m
  rw [← hcard, Finset.card_product, Nat.cast_mul, pow_add]
  have he : surplus.card = 2 ^ e := by
    simp [surplus]
  rw [he, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- A verifier reads the seed prefix after a polynomial-time input preprocessing step. -/
def prefixSeedVerifier (prepare : List Bool → List Bool) (seedLength : List Bool → ℕ)
    (verifier : Language) : Language :=
  {code |
    let x := prepare (pairFst (pairFst code))
    pair (pair x ((pairSnd (pairFst code)).take (seedLength x))) (pairSnd code) ∈ verifier}

/-- Truncating the seed and preparing the input preserve polynomial verification. -/
theorem prefixSeedVerifier_mem_P {prepare : List Bool → List Bool} (hp : prepare ∈ FP)
    {seedLength : List Bool → ℕ} (hR : UnaryFn seedLength)
    {verifier : Language} (hV : verifier ∈ P) :
    prefixSeedVerifier prepare seedLength verifier ∈ P := by
  have hx := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) hp
  have hseed := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hprefix := take_mem_FP hseed (hR.comp hx)
  exact mem_P_of_fpPred ((fpPred_of_mem_P hV).comp
    (mem_FP_pair (mem_FP_pair hx hprefix) pairSnd_mem_FP))

/-- The prefix verifier has exactly the original count at the shortened seed. -/
theorem witnessCount_prefixSeed (prepare : List Bool → List Bool)
    (seedLength : List Bool → ℕ) (verifier : Language)
    (k : ℕ) (x seed : List Bool) :
    witnessCount (prefixSeedVerifier prepare seedLength verifier) k (pair x seed) =
      witnessCount verifier k (pair (prepare x) (seed.take (seedLength (prepare x)))) := by
  simp only [witnessCount, prefixSeedVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair]

/-- A polynomial-budget common seed and accuracy two suffice for randomized exact counting. -/
theorem mem_BPSharpP_of_seedCounts {f : List Bool → ℕ}
    {seedLength witnessLength : List Bool → ℕ} (hR : UnaryFn seedLength)
    (hZ : UnaryFn witnessLength) {verifier : Language} (hV : verifier ∈ P)
    (hsuccess : ∀ x, (3 / 4 : ℝ) ≤ seedFraction (seedLength (accuracyPair x 2))
      (fun R => countOnSeed verifier witnessLength (accuracyPair x 2) R = f x)) :
    f ∈ BPSharpP := by
  let prepare := fun x => accuracyPair x 2
  have hp : prepare ∈ FP := accuracyPair_mem_FP (UnaryFn.const 2)
  let V := prefixSeedVerifier prepare seedLength verifier
  let L := fun z => witnessLength (prepare (pairFst z))
  let g := fun z => witnessCount V (L z) z
  have hg : g ∈ SharpP := mem_SharpP_of_unary_length
    (hZ.comp (mem_FP_comp pairFst_mem_FP hp)) (prefixSeedVerifier_mem_P hp hR hV) (fun _ => rfl)
  obtain ⟨q, hq⟩ := unaryFn_polynomial_bound (hR.comp hp)
  refine ⟨g, hg, q, fun x => ?_⟩
  have hlarge : (3 / 4 : ℝ) ≤ seedFraction (q.eval x.length)
      (fun R => g (pair x R) = f x) := by
    have heq : (fun R => g (pair x R) = f x) =
        fun R => countOnSeed verifier witnessLength (prepare x)
          (R.take (seedLength (prepare x))) = f x := by
      funext R
      simp only [g, L, pairFst_pair, V, witnessCount_prefixSeed, countOnSeed]
    rw [heq, seedFraction_take (hq x)
      (fun R => countOnSeed verifier witnessLength (prepare x) R = f x)]
    exact hsuccess x
  let good := (Finset.univ : Finset (Fin (q.eval x.length) → Bool)).filter
    (fun R => g (pair x (List.ofFn R)) = f x)
  change 2 * 2 ^ q.eval x.length ≤ 3 * good.card
  have hfraction : seedFraction (q.eval x.length) (fun R => g (pair x R) = f x) =
      (good.card : ℝ) / 2 ^ q.eval x.length := by
    unfold seedFraction
    apply congrArg (fun t : Finset (Fin (q.eval x.length) → Bool) =>
      (t.card : ℝ) / 2 ^ q.eval x.length)
    ext R
    simp only [good, Finset.mem_filter]
  rw [hfraction] at hlarge
  have hd : 0 < (2 : ℝ) ^ q.eval x.length := by positivity
  have hm := (le_div_iff₀ hd).mp hlarge
  have hscaled : (2 : ℝ) * (2 : ℝ) ^ q.eval x.length ≤ 3 * (good.card : ℝ) := by
    calc
      _ ≤ 3 * ((3 / 4 : ℝ) * 2 ^ q.eval x.length) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)
  exact_mod_cast hscaled

end RelativizedClasses
