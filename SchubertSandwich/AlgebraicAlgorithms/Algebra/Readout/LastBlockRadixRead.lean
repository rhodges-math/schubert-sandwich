import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.LastBlockRadixOrder
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial

/-! # Exact coefficient readout across the block coordinate permutation -/

namespace PolynomialSystems

open MvPolynomial

variable {a k : ℕ}

private theorem mappedFiberDigit {a k : ℕ} (e : Fin (a + k + 1) →₀ ℕ) (i : Fin k) :
    (e.mapDomain (lastBlockFiberOrder a k)) (i.castAdd (a + 1)) = e ((i.natAdd a).castAdd 1) := by
  rw [← show lastBlockFiberOrder a k ((i.natAdd a).castAdd 1) = i.castAdd (a + 1) from
    Fin.ext (lastBlockFiberOrder_fiber i)]
  exact Finsupp.mapDomain_apply_of_injective (lastBlockFiberOrder a k).injective _ _

private theorem mappedBaseDigit {a k : ℕ} (e : Fin (a + k + 1) →₀ ℕ) (i : Fin a) :
    (e.mapDomain (lastBlockFiberOrder a k)) ((i.castAdd 1).natAdd k) = e ((i.castAdd
      k).castAdd 1) := by
  rw [← show lastBlockFiberOrder a k ((i.castAdd k).castAdd 1) = (i.castAdd 1).natAdd k from
    Fin.ext (lastBlockFiberOrder_base i)]
  exact Finsupp.mapDomain_apply_of_injective (lastBlockFiberOrder a k).injective _ _

private theorem mappedFreeDigit {a k : ℕ} (e : Fin (a + k + 1) →₀ ℕ) :
    (e.mapDomain (lastBlockFiberOrder a k)) (((0 : Fin 1).natAdd a).natAdd k) =
      e ((0 : Fin 1).natAdd (a + k)) := by
  rw [← show lastBlockFiberOrder a k ((0 : Fin 1).natAdd (a + k)) = ((0 : Fin 1).natAdd
    a).natAdd k from
    Fin.ext (lastBlockFiberOrder_free (a := a) (k := k))]
  exact Finsupp.mapDomain_apply_of_injective (lastBlockFiberOrder a k).injective _ _

/-- The mixed-radix permutation reads the original address even when one of the blocks is empty. -/
theorem lastBlockSourceAddress_radixExponent {B : ℕ} (hB : 1 < B)
    (e : Fin (a + k + 1) →₀ ℕ) (he : ∀ i, e i < B) :
    lastBlockSourceAddress B a k (radixExponent B (e.mapDomain (lastBlockFiberOrder a k)))
      = radixExponent B e := by
  let p (i : Fin a) := e ((i.castAdd k).castAdd 1)
  let f (i : Fin k) := e ((i.natAdd a).castAdd 1)
  let z := e ((0 : Fin 1).natAdd (a + k))
  let E := e.mapDomain (lastBlockFiberOrder a k)
  have hOldList : List.ofFn (e : Fin (a + k + 1) → ℕ) = (List.ofFn p ++ List.ofFn f) ++ [z] := by
    rw [List.ofFn_add (n := a + k) (m := 1), List.ofFn_add (n := a) (m := k), List.ofFn_succ,
      List.ofFn_zero]
    rfl
  have hNewList : List.ofFn (E : Fin (k + (a + 1)) → ℕ) = List.ofFn f ++ (List.ofFn p ++ [z]) := by
    rw [List.ofFn_add (n := k) (m := a + 1), List.ofFn_add (n := a) (m := 1)]
    congr 1
    · apply congrArg List.ofFn
      funext i
      exact mappedFiberDigit e i
    · congr 1
      · apply congrArg List.ofFn
        funext i
        exact mappedBaseDigit e i
      · rw [List.ofFn_succ, List.ofFn_zero]
        exact congrArg (fun t : ℕ => [t]) (mappedFreeDigit e)
  let x := Nat.ofDigits B (List.ofFn f)
  let y := Nat.ofDigits B (List.ofFn p)
  have hx : x < B ^ k := by
    unfold x
    apply (Nat.ofDigits_lt_base_pow_length hB _).trans_eq (by rw [List.length_ofFn])
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact he _
  have hy : y < B ^ a := by
    unfold y
    apply (Nat.ofDigits_lt_base_pow_length hB _).trans_eq (by rw [List.length_ofFn])
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact he _
  rw [radixExponent, hNewList, radixExponent, hOldList, List.append_assoc]
  simp only [Nat.ofDigits_append, List.length_ofFn, Nat.ofDigits_singleton]
  exact lastBlockSourceAddress_apply (Nat.zero_lt_of_lt hB) hx hy

/-- Read a renamed integer coefficient at its original dense index. -/
theorem coeff_radixPolynomial_lastBlock {B : ℕ} (hB : 1 < B)
    (p : MvPolynomial (Fin (a + k + 1)) ℤ) (hp : p.totalDegree < B)
    (f : Fin (k + (a + 1)) →₀ ℕ) (hf : ∀ i, f i < B) :
    (radixPolynomial B (rename (lastBlockFiberOrder a k) p)).coeff (radixExponent B f) =
      (radixPolynomial B p).coeff (lastBlockSourceAddress B a k (radixExponent B f)) := by
  let L := lastBlockFiberOrder a k
  let D := Finsupp.equivCongrLeft (M := ℕ) L
  let e := D.symm f
  have he : ∀ i, e i < B := fun i => hf (L i)
  have hf' : e.mapDomain L = f := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    exact D.apply_symm_apply f
  rw [← hf', lastBlockSourceAddress_radixExponent hB e he, coeff_radixPolynomial _ hB _ hp e he,
    coeff_radixPolynomial _ hB _ ((totalDegree_rename_le L p).trans_lt hp) _ (hf' ▸ hf)]
  exact coeff_rename_mapDomain L L.injective _ _

end PolynomialSystems
