import SchubertSandwich.PolynomialSystems.Elimination.SignVectorDNF

/-! # Disjunctive normal form in the order of a finite sign table -/

namespace PolynomialSystems

variable {m : ℕ}

/-- Each atom of a row uses the polynomial and its sign in the table's existing order. -/
def indexedSignClause (p : Fin m → Polynomial ℤ) (s : Fin m → SignType) :
    List UnivariateSignAtom :=
  List.ofFn fun i => ⟨p i, signTypeTest (s i)⟩

/-- The accepted table rows are the clauses of the output. -/
def indexedSignDNF (p : Fin m → Polynomial ℤ) (rows : List (Fin m → SignType)) : RealQEOutput :=
  rows.map (indexedSignClause p)

/-- The clause at a natural index is absent exactly when the corresponding row is absent. -/
theorem indexedSignDNF_getElem? (p : Fin m → Polynomial ℤ) (rows : List (Fin m → SignType))
    (i : ℕ) : (indexedSignDNF p rows)[i]? = (rows[i]?).map (indexedSignClause p) := by
  rw [indexedSignDNF, List.getElem?_map]

/-- A valid position in a row describes the corresponding sign of the corresponding polynomial. -/
theorem indexedSignClause_getElem? (p : Fin m → Polynomial ℤ) (s : Fin m → SignType)
    (i : Fin m) :
    (indexedSignClause p s)[i.val]? = some ⟨p i, signTypeTest (s i)⟩ := by
  rw [indexedSignClause, List.getElem?_ofFn, dite_eq_left i.isLt]

/-- Output rows accept exactly the retained sign patterns. -/
theorem indexedSignDNF_holds_iff (p : Fin m → Polynomial ℤ)
    (rows : List (Fin m → SignType)) (x : ℝ) :
    (indexedSignDNF p rows).holds x ↔
      (fun j => SignType.sign ((p j).eval₂ (Int.castRingHom ℝ) x)) ∈ rows := by
  change (∃ c ∈ rows.map (indexedSignClause p), ∀ a ∈ c, a.holds x) ↔ _
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    have he : (fun j => SignType.sign ((p j).eval₂ (Int.castRingHom ℝ) x)) = s := by
      funext j
      exact (signTypeTest_holds_iff _ _).mp
        (h ⟨p j, signTypeTest (s j)⟩ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    rwa [he]
  · intro h
    refine ⟨_, List.mem_map.mpr ⟨_, h, rfl⟩, fun a ha => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (show a ∈ List.ofFn _ from ha)
    exact (signTypeTest_holds_iff _ _).mpr rfl

/-- Each row has a fixed number of atom records. -/
theorem indexedSignDNF_size (p : Fin m → Polynomial ℤ) (rows : List (Fin m → SignType)) :
    (indexedSignDNF p rows).length = rows.length ∧
      (indexedSignDNF p rows).flatten.length = rows.length * m := by
  refine ⟨List.length_map _, ?_⟩
  induction rows with
  | nil => simp [indexedSignDNF]
  | cons s rows ih =>
    change (indexedSignClause p s ++ (indexedSignDNF p rows).flatten).length = _
    rw [List.length_append, ih, indexedSignClause, List.length_ofFn, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

end PolynomialSystems
