import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetEncoding
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-!
# Uniform word arithmetic for matrix derivative entries

Each product-rule entry is a sum of a fixed list of component products over the matrix index.
The same word program handles the one, two, or four product-rule terms and keeps one fixed width.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming

/-- Read one value or derivative component at a natural matrix coordinate. -/
def natJetRead (W n : ℕ) (x : List Bool) (c i j : ℕ) : List Bool :=
  blockOf W x (natJetIndex n c i j)

/-- One scalar multiplication term in a matrix derivative product. -/
def natJetProductTerm (W n : ℕ) (x y : List Bool) (c e i j k : ℕ) : List Bool :=
  wmul (natJetRead W n x c i k) (natJetRead W n y e k j)

/-- Add a finite list of component products at one summation index. -/
def natJetTermSum (W n : ℕ) (x y : List Bool) (terms : List (ℕ × ℕ)) (i j k : ℕ) : List Bool :=
  terms.foldr (fun c acc => wadd (natJetProductTerm W n x y c.1 c.2 i j k) acc) (word W 0)

/-- Sum the component products over all finite matrix indices. -/
def natJetProductSum (W n : ℕ) (x y : List Bool) (terms : List (ℕ × ℕ)) (i j : ℕ) : List Bool :=
  sumWords W (natJetTermSum W n x y terms i j) n

/-- A derivative entry read has exactly its declared signed-word width. -/
theorem length_natJetRead (W n : ℕ) (x : List Bool) (c i j : ℕ) :
    (natJetRead W n x c i j).length = W := length_blockOf _ _ _

/-- A scalar matrix-product term has the same signed-word width. -/
theorem length_natJetProductTerm (W n : ℕ) (x y : List Bool) (c e i j k : ℕ) :
    (natJetProductTerm W n x y c e i j k).length = W := by
  rw [natJetProductTerm, length_wmul, length_natJetRead]

/-- Adding any finite component-product list keeps the signed-word width. -/
theorem length_natJetTermSum (W n : ℕ) (x y : List Bool) (terms : List (ℕ × ℕ)) (i j k : ℕ) :
    (natJetTermSum W n x y terms i j k).length = W := by
  induction terms with
  | nil => exact length_word _ _
  | cons c tail ih =>
    change (wadd (natJetProductTerm W n x y c.1 c.2 i j k)
      (natJetTermSum W n x y tail i j k)).length = W
    rw [length_wadd _ _ (by rw [length_natJetProductTerm, ih]), length_natJetProductTerm]

/-- Summation over the finite matrix dimension keeps the signed-word width. -/
theorem length_natJetProductSum (W n : ℕ) (x y : List Bool) (terms : List (ℕ × ℕ)) (i j : ℕ) :
    (natJetProductSum W n x y terms i j).length = W :=
  length_sumWords (fun k => length_natJetTermSum W n x y terms i j k) n

/-- Row-major positions are polynomial-time natural numbers in unary. -/
theorem rowMajorIndex_unary {I J N : List Bool → ℕ}
    (hI : UnaryFn I) (hJ : UnaryFn J) (hN : UnaryFn N) :
    UnaryFn fun z => rowMajorIndex (I z) (J z) (N z) := (hI.mul hN).add hJ

/-- Uniform derivative state positions are polynomial-time natural numbers in unary. -/
theorem natJetIndex_unary {N C I J : List Bool → ℕ}
    (hN : UnaryFn N) (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J) :
    UnaryFn fun z => natJetIndex (N z) (C z) (I z) (J z) :=
  rowMajorIndex_unary (rowMajorIndex_unary hC hI hN) hJ hN

/-- Uniform derivative state lengths are polynomial-time natural numbers in unary. -/
theorem natJetStateLength_unary {N D : List Bool → ℕ} (hN : UnaryFn N) (hD : UnaryFn D) :
    UnaryFn fun z => natJetStateLength (N z) (D z) :=
  ((((UnaryFn.const 1).add hD).add (hD.mul hD)).mul hN).mul hN

/-- Reading a derivative component at polynomial-time unary coordinates is polynomial-time. -/
theorem natJetRead_mem_FP {W N C I J : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hN : UnaryFn N) (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hX : X ∈ FP) : (fun z => natJetRead (W z) (N z) (X z) (C z) (I z) (J z)) ∈ FP :=
  blockOf_mem_FP hW hX (natJetIndex_unary hN hC hI hJ)

/-- Each scalar matrix-product term is polynomial-time in all unary coordinates. -/
theorem natJetProductTerm_mem_FP {W N C E I J K : List Bool → ℕ}
    {X Y : List Bool → List Bool} (hW : UnaryFn W) (hN : UnaryFn N)
    (hC : UnaryFn C) (hE : UnaryFn E) (hI : UnaryFn I) (hJ : UnaryFn J) (hK : UnaryFn K)
    (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => natJetProductTerm (W z) (N z) (X z) (Y z) (C z) (E z) (I z) (J z) (K z)) ∈ FP :=
  wmul_mem_FP (natJetRead_mem_FP hW hN hC hI hK hX)
    (natJetRead_mem_FP hW hN hE hK hJ hY)

/-- A fixed finite list of polynomial-time component products has a polynomial-time word sum. -/
theorem natJetTermSum_mem_FP {W N I J K : List Bool → ℕ} {X Y : List Bool → List Bool}
    (terms : List ((List Bool → ℕ) × (List Bool → ℕ)))
    (hterms : ∀ c ∈ terms, UnaryFn c.1 ∧ UnaryFn c.2)
    (hW : UnaryFn W) (hN : UnaryFn N) (hI : UnaryFn I) (hJ : UnaryFn J) (hK : UnaryFn K)
    (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => natJetTermSum (W z) (N z) (X z) (Y z)
      (terms.map fun c => (c.1 z, c.2 z)) (I z) (J z) (K z)) ∈ FP := by
  induction terms with
  | nil => exact WordFn.const hW 0
  | cons c tail ih =>
    have hc := hterms c List.mem_cons_self
    have ht := ih fun t ht => hterms t (List.mem_cons_of_mem c ht)
    exact wadd_mem_FP (natJetProductTerm_mem_FP hW hN hc.1 hc.2 hI hJ hK hX hY) ht

/-- Summation of a fixed component-product list over a unary matrix dimension is polynomial-time. -/
theorem natJetProductSum_mem_FP {W N I J : List Bool → ℕ} {X Y : List Bool → List Bool}
    (terms : List ((List Bool → ℕ) × (List Bool → ℕ)))
    (hterms : ∀ c ∈ terms, UnaryFn c.1 ∧ UnaryFn c.2)
    (hW : UnaryFn W) (hN : UnaryFn N) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => natJetProductSum (W z) (N z) (X z) (Y z)
      (terms.map fun c => (c.1 z, c.2 z)) (I z) (J z)) ∈ FP := by
  let liftedTerms := terms.map fun c =>
    ((fun q => c.1 (pairFst q)), (fun q => c.2 (pairFst q)))
  have hlift : ∀ c ∈ liftedTerms, UnaryFn c.1 ∧ UnaryFn c.2 := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact ⟨(hterms b hb).1.comp pairFst_mem_FP, (hterms b hb).2.comp pairFst_mem_FP⟩
  have hbody := natJetTermSum_mem_FP liftedTerms hlift (hW.comp pairFst_mem_FP)
    (hN.comp pairFst_mem_FP) (hI.comp pairFst_mem_FP) (hJ.comp pairFst_mem_FP) UnaryFn.idx
    (mem_FP_comp pairFst_mem_FP hX) (mem_FP_comp pairFst_mem_FP hY)
  apply sumWords_mem_FP hW hN
  · simpa only [liftedTerms, List.map_map, Function.comp_def] using hbody
  · intro z k
    exact length_natJetTermSum _ _ _ _ _ _ _ _

/-- Correct component reads make a finite word sum the word of the corresponding integer sum. -/
theorem natJetTermSum_eq (W n : ℕ) (x y : List Bool) (terms : List (ℕ × ℕ))
    (A B : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ)
    (hx : ∀ c ∈ terms, natJetRead W n x c.1 i k = word W (A c.1 i k))
    (hy : ∀ c ∈ terms, natJetRead W n y c.2 k j = word W (B c.2 k j)) :
    natJetTermSum W n x y terms i j k =
      word W (terms.map (fun c => A c.1 i k * B c.2 k j)).sum := by
  induction terms with
  | nil => rfl
  | cons c tail ih =>
    change wadd (natJetProductTerm W n x y c.1 c.2 i j k)
      (natJetTermSum W n x y tail i j k) =
        word W (A c.1 i k * B c.2 k j + (tail.map (fun c => A c.1 i k * B c.2 k j)).sum)
    rw [natJetProductTerm, hx c List.mem_cons_self, hy c List.mem_cons_self, wmul_word,
      ih (fun t ht => hx t (List.mem_cons_of_mem c ht))
        (fun t ht => hy t (List.mem_cons_of_mem c ht)), wadd_word]

/-- Correct matrix component reads give the word of the full finite product-rule sum. -/
theorem natJetProductSum_eq (W n : ℕ) (x y : List Bool) (terms : List (ℕ × ℕ))
    (A B : ℕ → ℕ → ℕ → ℤ) (i j : ℕ)
    (hx : ∀ k < n, ∀ c ∈ terms, natJetRead W n x c.1 i k = word W (A c.1 i k))
    (hy : ∀ k < n, ∀ c ∈ terms, natJetRead W n y c.2 k j = word W (B c.2 k j)) :
    natJetProductSum W n x y terms i j =
      word W (∑ k ∈ Finset.range n, (terms.map fun c => A c.1 i k * B c.2 k j).sum) := by
  exact sumWords_eq fun k hk => natJetTermSum_eq W n x y terms A B i j k (hx k hk) (hy k hk)

end DyadicEvaluation
