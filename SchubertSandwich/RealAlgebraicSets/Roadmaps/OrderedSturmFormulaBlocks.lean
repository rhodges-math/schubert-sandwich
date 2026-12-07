import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmTransfer

/-! # Renaming and quantifying blocks in polynomial formulas -/
namespace PolynomialSystems

open MvPolynomial

/-- Rename the variables of a sign tree. -/
noncomputable def PolynomialSignTree.rename {n m : ℕ} (index : Fin n → Fin m) :
    PolynomialSignTree n → PolynomialSignTree m
  | .truth b => .truth b
  | .test comparison p => .test comparison (MvPolynomial.rename index p)
  | .neg f => .neg (rename index f)
  | .conj f g => .conj (rename index f) (rename index g)
  | .disj f g => .disj (rename index f) (rename index g)

/-- The renamed tree reads the original assignment along the index map. -/
theorem PolynomialSignTree.rename_holds {K : Type*} [Field K] [LinearOrder K]
    {n m : ℕ} (index : Fin n → Fin m) (f : PolynomialSignTree n) (x : Fin m → K) :
    (f.rename index).holds x ↔ f.holds (x ∘ index) := by
  induction f with
  | truth b => rfl
  | test s p =>
    change signTestInField s (eval₂ (Int.castRingHom K) x (MvPolynomial.rename index p)) ↔
      signTestInField s (eval₂ (Int.castRingHom K) (x ∘ index) p)
    rw [eval₂_rename]
  | neg f ih => exact not_congr ih
  | conj f g hf hg => exact and_congr hf hg
  | disj f g hf hg => exact or_congr hf hg

private def underBinder {n m : ℕ} (index : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cons 0 (Fin.succ ∘ index)

private theorem cons_comp_underBinder {K : Type*} {n m : ℕ} (index : Fin n → Fin m)
    (x : Fin m → K) (t : K) :
    Fin.cons t x ∘ underBinder index = Fin.cons t (x ∘ index) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [underBinder]

/-- Rename free variables under all the quantifiers. -/
noncomputable def OrderedPolynomialFormula.rename :
    {n m : ℕ} → (Fin n → Fin m) → OrderedPolynomialFormula n → OrderedPolynomialFormula m
  | _, _, index, .quantifierFree f => .quantifierFree (f.rename index)
  | _, _, index, .neg f => .neg (rename index f)
  | _, _, index, .conj f g => .conj (rename index f) (rename index g)
  | _, _, index, .disj f g => .disj (rename index f) (rename index g)
  | _, _, index, .exists' f => .exists' (rename (underBinder index) f)
  | _, _, index, .forall' f => .forall' (rename (underBinder index) f)

/-- Renaming free variables commutes with interpretation. -/
theorem OrderedPolynomialFormula.rename_holds {K : Type*} [Field K] [LinearOrder K]
    {n m : ℕ} (f : OrderedPolynomialFormula n) (index : Fin n → Fin m) (x : Fin m → K) :
    (f.rename index).holds x ↔ f.holds (x ∘ index) := by
  induction f generalizing m with
  | quantifierFree f => exact f.rename_holds index x
  | neg f ih => exact not_congr (ih index x)
  | conj f g hf hg => exact and_congr (hf index x) (hg index x)
  | disj f g hf hg => exact or_congr (hf index x) (hg index x)
  | exists' f ih =>
    exact exists_congr (fun t => by
      have h := ih (underBinder index) (Fin.cons t x)
      rw [cons_comp_underBinder] at h
      exact h)
  | forall' f ih =>
    exact forall_congr' (fun t => by
      have h := ih (underBinder index) (Fin.cons t x)
      rw [cons_comp_underBinder] at h
      exact h)

/-- Place a vector of quantified coordinates before an old assignment. -/
def prependVector {K : Type*} {n : ℕ} (x : Fin n → K) :
    (w : ℕ) → (Fin w → K) → (Fin (n + w) → K)
  | 0, _ => x
  | w + 1, y => Fin.cons (y 0) (prependVector x w (y ∘ Fin.succ))

/-- Locate a coordinate in the prepended vector. -/
def prependedIndex (n : ℕ) : (w : ℕ) → Fin w → Fin (n + w)
  | 0 => Fin.elim0
  | w + 1 => Fin.cons 0 (Fin.succ ∘ prependedIndex n w)

/-- Locate a coordinate in the original vector after prepending a block. -/
def originalIndex (n : ℕ) : (w : ℕ) → Fin n → Fin (n + w)
  | 0 => id
  | w + 1 => Fin.succ ∘ originalIndex n w

/-- A prepended coordinate reads from the new vector. -/
@[simp] theorem prependVector_prependedIndex {A : Type*} {n : ℕ} (x : Fin n → A)
    (w : ℕ) (y : Fin w → A) (i : Fin w) :
    prependVector x w y (prependedIndex n w i) = y i := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih => refine Fin.cases ?_ (fun j => ?_) i <;> simp [prependVector, prependedIndex, ih]

/-- An original coordinate reads from the original vector. -/
@[simp] theorem prependVector_originalIndex {A : Type*} {n : ℕ} (x : Fin n → A)
    (w : ℕ) (y : Fin w → A) (i : Fin n) :
    prependVector x w y (originalIndex n w i) = x i := by
  induction w with
  | zero => rfl
  | succ w ih => simp [prependVector, originalIndex, ih]

/-- Applying a map to the vectors commutes with prepending them. -/
theorem prependVector_comp {X Y : Type*} (f : X → Y) {m : ℕ} (x : Fin m → X)
    (n : ℕ) (y : Fin n → X) :
    prependVector (f ∘ x) n (f ∘ y) = f ∘ prependVector x n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prependVector
    have hl := ih (y ∘ Fin.succ)
    change Fin.cons (α := fun _ : Fin (m + n + 1) => Y)
      (f (y 0)) (prependVector (f ∘ x) n (f ∘ (y ∘ Fin.succ))) = _
    rw [hl]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Bind the first coordinates in the block existentially. -/
def OrderedPolynomialFormula.existsBlock {n : ℕ} :
    (width : ℕ) → OrderedPolynomialFormula (n + width) → OrderedPolynomialFormula n
  | 0, f => f
  | width + 1, f => existsBlock width (.exists' f)

/-- Bind the first coordinates in the block universally. -/
def OrderedPolynomialFormula.forallBlock {n : ℕ} :
    (width : ℕ) → OrderedPolynomialFormula (n + width) → OrderedPolynomialFormula n
  | 0, f => f
  | width + 1, f => forallBlock width (.forall' f)

/-- The existential block quantifies over vectors of the given width. -/
theorem OrderedPolynomialFormula.holds_existsBlock {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (x : Fin n → K) (w : ℕ) (f : OrderedPolynomialFormula (n + w)) :
    (existsBlock w f).holds x ↔ ∃ y : Fin w → K, f.holds (prependVector x w y) := by
  induction w with
  | zero =>
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ w ih =>
    rw [existsBlock, ih]
    constructor
    · rintro ⟨y, t, ht⟩
      refine ⟨Fin.cons t y, ?_⟩
      simpa [prependVector, Function.comp_def] using ht
    · rintro ⟨y, hy⟩
      exact ⟨y ∘ Fin.succ, y 0, hy⟩

/-- The universal block quantifies over vectors of the given width. -/
theorem OrderedPolynomialFormula.holds_forallBlock {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (x : Fin n → K) (w : ℕ) (f : OrderedPolynomialFormula (n + w)) :
    (forallBlock w f).holds x ↔ ∀ y : Fin w → K, f.holds (prependVector x w y) := by
  induction w with
  | zero => exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ w ih =>
    rw [forallBlock, ih]
    constructor
    · intro h y
      exact h (y ∘ Fin.succ) (y 0)
    · intro h y t
      simpa [prependVector, Function.comp_def] using h (Fin.cons t y)

end PolynomialSystems
