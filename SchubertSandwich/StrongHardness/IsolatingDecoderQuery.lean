import SchubertSandwich.StrongHardness.CertifiedWords
import Complexitylib.Mathlib.NatBits

/-! # Isolation queries for certified words

The decoder of a certified word receives a rank, a modulus and a residue in binary. For each
coordinate it asks whether some certified word of the given rank and length has the residue
and a one in that coordinate. A query lists the rank, the length and the coordinate in unary,
followed by the binary modulus and residue.
-/

namespace StrongHardness

open Complexity

/-- Advice encoding of a rank, a modulus and a residue (binary, self-delimiting). -/
def decoderAdvice (n p r : ℕ) : List Bool :=
  pair n.bits (pair p.bits r.bits)

/-- The advice has length linear in the binary sizes of the rank, modulus and residue. -/
theorem decoderAdvice_length (n p r : ℕ) :
    (decoderAdvice n p r).length ≤ 4 * (Nat.size n + Nat.size p + Nat.size r + 1) := by
  simp only [decoderAdvice, pair_length, Nat.size_eq_bits_len]
  omega

/-- The query asking for a certified word of rank `n` and length `L` with residue `r` modulo `p`
and a one at coordinate `j`. -/
def isolationQuery (n L p r j : ℕ) : List Bool :=
  pair (List.replicate n true)
    (pair (List.replicate L true) (pair (pair p.bits r.bits) (List.replicate j true)))

/-- The rank field of a query, read in unary. -/
def queryRank (x : List Bool) : ℕ := (pairFst x).length

/-- The length field of a query, read in unary. -/
def queryLength (x : List Bool) : ℕ := (pairFst (pairSnd x)).length

/-- The modulus field of a query, read in binary with the least significant bit first. -/
def queryModulus (x : List Bool) : ℕ := Nat.fromBitsLE (pairFst (pairFst (pairSnd (pairSnd x))))

/-- The residue field of a query, read in binary with the least significant bit first. -/
def queryResidue (x : List Bool) : ℕ := Nat.fromBitsLE (pairSnd (pairFst (pairSnd (pairSnd x))))

/-- The coordinate field of a query, read in unary. -/
def queryIndex (x : List Bool) : ℕ := (pairSnd (pairSnd (pairSnd x))).length

/-- The queries answered positively: some certified word of the queried rank and length has
the queried residue and a one at the queried coordinate. -/
def isolationQueryLanguage (check : List Bool → Bool) (certLength : Polynomial ℕ) :
    Language :=
  {x | ∃ w, CertifiedWord check certLength (queryRank x) (queryLength x) w ∧
    wordValue w % queryModulus x = queryResidue x ∧ w[queryIndex x]? = some true}

/-- The value of a word is its little-endian binary value. -/
theorem wordValue_eq_fromBitsLE (w : List Bool) : wordValue w = Nat.fromBitsLE w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [wordValue, Nat.fromBitsLE_cons, ih]

/-- An encoded query is answered positively exactly when the corresponding certified word
exists. -/
theorem isolationQuery_mem_iff {check : List Bool → Bool} {certLength : Polynomial ℕ}
    {n L p r j : ℕ} :
    isolationQuery n L p r j ∈ isolationQueryLanguage check certLength ↔
      ∃ w, CertifiedWord check certLength n L w ∧ wordValue w % p = r ∧ w[j]? = some true := by
  simp only [isolationQueryLanguage, isolationQuery, queryRank, queryLength, queryModulus,
    queryResidue, queryIndex, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair,
    List.length_replicate, Nat.fromBitsLE_bits]

/-- With a unique certified word in the residue class, a query reads one of its bits. -/
theorem isolationQuery_mem_iff_bit {check : List Bool → Bool} {certLength : Polynomial ℕ}
    {n L p : ℕ} {w : List Bool} (hw : CertifiedWord check certLength n L w)
    (huniq : ∀ w', CertifiedWord check certLength n L w' →
      wordValue w' % p = wordValue w % p → w' = w)
    {j : ℕ} (hj : j < w.length) :
    isolationQuery n L p (wordValue w % p) j ∈ isolationQueryLanguage check certLength ↔
      w[j] = true := by
  rw [isolationQuery_mem_iff]
  constructor
  · rintro ⟨w', hw', hres, hbit⟩
    obtain rfl := huniq w' hw' hres
    rw [List.getElem?_eq_getElem hj] at hbit
    exact Option.some.inj hbit
  · intro hbit
    exact ⟨w, hw, rfl, by rw [List.getElem?_eq_getElem hj, hbit]⟩

end StrongHardness
