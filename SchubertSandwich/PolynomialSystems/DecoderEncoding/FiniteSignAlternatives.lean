import SchubertSandwich.PolynomialSystems.DecoderEncoding.ExistentialSigns
import Mathlib.Data.Fintype.EquivFin

/-! # Combining shared sign conditions with a finite choice of clauses -/

noncomputable section

namespace PolynomialSystems

/-- A disjunction whose alternatives are conjunctions of stored signs. -/
def SignFormula.chooseSigns {atoms : ℕ} : List (List (Fin atoms)) → SignFormula atoms
  | [] => .truth false
  | clause :: clauses => .disj (.conjoin clause) (.chooseSigns clauses)

/-- The disjunction holds precisely when one clause's signs all hold. -/
theorem SignFormula.chooseSigns_holds {atoms : ℕ} (v : Fin atoms → Prop)
    (clauses : List (List (Fin atoms))) : (.chooseSigns clauses : SignFormula atoms).holds v ↔
      ∃ clause ∈ clauses, ∀ i ∈ clause, v i := by
  induction clauses with
  | nil => simp [SignFormula.chooseSigns, SignFormula.holds]
  | cons clause clauses ih =>
    simp only [SignFormula.chooseSigns, SignFormula.holds, SignFormula.conjoin_holds, ih]
    constructor
    · rintro (h | ⟨c, hc, h⟩)
      · exact ⟨clause, List.mem_cons_self, h⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, h⟩
    · rintro ⟨c, hc, h⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl h
      · exact Or.inr ⟨c, hc, h⟩

/-- The syntax tree has polynomial size in the number and maximum width of its clauses. -/
theorem SignFormula.chooseSigns_size_le {atoms B : ℕ} (clauses : List (List (Fin atoms)))
    (hB : ∀ c ∈ clauses, c.length ≤ B) :
    (.chooseSigns clauses : SignFormula atoms).size ≤ (2 * B + 2) * clauses.length + 1 := by
  induction clauses with
  | nil => simp [SignFormula.chooseSigns, SignFormula.size]
  | cons c cs ih =>
    simp only [SignFormula.chooseSigns, SignFormula.size, SignFormula.conjoin_size,
      List.length_cons]
    have hc := hB c List.mem_cons_self
    have hcs := ih fun c' hc' => hB c' (List.mem_cons_of_mem _ hc')
    rw [Nat.mul_succ]
    omega

/-- Enumerate the signs in a finite labelled family. -/
def signIndices {ι : Type*} [Fintype ι] {atoms : ℕ} (f : ι → Fin atoms) : List (Fin atoms) :=
  List.ofFn (f ∘ (Fintype.equivFin ι).symm)

/-- The enumerated indices give every sign in the finite labelled family. -/
theorem signIndices_holds {ι : Type*} [Fintype ι] {atoms : ℕ}
    (f : ι → Fin atoms) (v : Fin atoms → Prop) :
    (.conjoin (signIndices f) : SignFormula atoms).holds v ↔ ∀ i, v (f i) := by
  rw [SignFormula.conjoin_holds]
  constructor
  · intro h i
    apply h
    apply List.mem_ofFn.mpr
    exact ⟨Fintype.equivFin ι i, by simp⟩
  · intro h i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact h _

end PolynomialSystems
