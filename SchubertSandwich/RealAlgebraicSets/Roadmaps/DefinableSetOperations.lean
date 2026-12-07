import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableIntersections

/-! # Projection and coordinate pullback of polynomial descriptions -/

namespace PolynomialSystems.PolynomiallyDefinableSet

open Set

variable {K : Type*} [Field K] [LinearOrder K] {d e : ℕ}

/-- Complement a definable set. -/
def compl (S : PolynomiallyDefinableSet K d) : PolynomiallyDefinableSet K d :=
  {S with formula := .neg S.formula}

/-- The complement description negates membership. -/
theorem points_compl (S : PolynomiallyDefinableSet K d) : S.compl.points = S.pointsᶜ := rfl

/-- Union of two definable sets. -/
noncomputable def union (A B : PolynomiallyDefinableSet K d) : PolynomiallyDefinableSet K d :=
  (A.compl.inter B.compl).compl

/-- Definable union has the usual interpretation. -/
theorem points_union (A B : PolynomiallyDefinableSet K d) : (A.union B).points =
    A.points ∪ B.points := by
  classical
  ext x
  rw [union, points_compl, Set.mem_compl_iff, mem_inter_iff, points_compl, points_compl]
  change ¬(x ∉ A.points ∧ x ∉ B.points) ↔ x ∈ A.points ∨ x ∈ B.points
  tauto

omit [LinearOrder K] in
/-- Extending the fixed parameters commutes with intersection. -/
theorem mapParameters_inter {L : Type*} [Field L] (g : K →+* L)
    (A B : PolynomiallyDefinableSet K d) :
    (A.inter B).mapParameters g = (A.mapParameters g).inter (B.mapParameters g) := by
  have he : g ∘ Fin.append A.parameters B.parameters =
      Fin.append (g ∘ A.parameters) (g ∘ B.parameters) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  unfold inter mapParameters
  rw [he]

/-- Pull back a definable set along a list of coordinate indices. -/
noncomputable def pullCoordinates (S : PolynomiallyDefinableSet K d)
    (index : Fin d → Fin e) : PolynomiallyDefinableSet K e :=
  let p := S.parameterCount
  let param := originalIndex p e
  let point := prependedIndex p e ∘ index
  ⟨p, S.parameters, S.formula.rename (prependVector param d point)⟩

/-- Coordinate pullback reads the selected coordinates. -/
theorem mem_pullCoordinates_iff (S : PolynomiallyDefinableSet K d) (index : Fin d → Fin e)
    (x : Fin e → K) : x ∈ (S.pullCoordinates index).points ↔ (x ∘ index) ∈ S.points := by
  let p := S.parameterCount
  let param := originalIndex p e
  let point := prependedIndex p e ∘ index
  let env := prependVector S.parameters e x
  have ha : env ∘ param = S.parameters := funext fun _ => prependVector_originalIndex _ _ _ _
  have hx : env ∘ point = x ∘ index := funext fun _ => prependVector_prependedIndex _ _ _ _
  change (S.formula.rename (prependVector param d point)).holds env ↔
    S.formula.holds (prependVector S.parameters d (x ∘ index))
  rw [OrderedPolynomialFormula.rename_holds, ← prependVector_comp, ha, hx]

private theorem prependVector_prependVector {A : Type*} {p : ℕ} (a : Fin p → A)
    (x : Fin d → A) (y : Fin e → A) :
    (prependVector a (d + e) (prependVector x e y) : Fin (p + (d + e)) → A) ∘
      Fin.cast (Nat.add_assoc p d e) = prependVector (prependVector a d x) e y := by
  induction e with
  | zero => rfl
  | succ e ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change prependVector a (d + e) (prependVector x e (y ∘ Fin.succ))
      ((Fin.cast (Nat.add_assoc p d e)) j) =
      prependVector (prependVector a d x) e (y ∘ Fin.succ) j
    exact congrFun (ih (y ∘ Fin.succ)) j

/-- Existentially project away the first block of free coordinates. -/
noncomputable def projectFirst (S : PolynomiallyDefinableSet K (d + e)) :
    PolynomiallyDefinableSet K d :=
  let p := S.parameterCount
  let index : Fin (p + (d + e)) → Fin (p + d + e) := Fin.cast (Nat.add_assoc p d e).symm
  ⟨p, S.parameters, .existsBlock e (S.formula.rename index)⟩

/-- The projection contains exactly the points which have a lift. -/
theorem mem_projectFirst_iff (S : PolynomiallyDefinableSet K (d + e)) (x : Fin d → K) :
    x ∈ S.projectFirst.points ↔ ∃ y : Fin e → K, prependVector x e y ∈ S.points := by
  let p := S.parameterCount
  let eq := Nat.add_assoc p d e
  let index := Fin.cast eq.symm
  change (OrderedPolynomialFormula.existsBlock e (S.formula.rename index)).holds
    (prependVector S.parameters d x) ↔ _
  rw [OrderedPolynomialFormula.holds_existsBlock]
  apply exists_congr
  intro y
  rw [OrderedPolynomialFormula.rename_holds]
  have he := congrArg (· ∘ index) (prependVector_prependVector S.parameters x y)
  change S.formula.holds (prependVector (prependVector S.parameters d x) e y ∘ index) ↔
    S.formula.holds (prependVector S.parameters (d + e) (prependVector x e y))
  rw [← he]
  have hcast : Fin.cast eq ∘ index = id := by
    funext i
    simp [index]
  rw [Function.comp_assoc, hcast, Function.comp_id]

end PolynomialSystems.PolynomiallyDefinableSet
