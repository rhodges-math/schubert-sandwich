import SchubertSandwich.RealAlgebraicSets.Roadmaps.UniformDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactComponentComparison
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RegularSublevels

/-! # First-order compatibility of two nested component descriptions -/

namespace RealAlgebraicSets

open Set PolynomialSystems OrderedPolynomialFormula

universe u

variable {m n : ℕ}

private def impl {d : ℕ} (f g : OrderedPolynomialFormula d) : OrderedPolynomialFormula d :=
  .disj (.neg f) g

private theorem holds_impl {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (f g : OrderedPolynomialFormula d) (x : Fin d → K) :
    (impl f g).holds x ↔ (f.holds x → g.holds x) := by
  classical
  change (¬f.holds x ∨ g.holds x) ↔ _
  tauto

private def sameTruth {d : ℕ} (f g : OrderedPolynomialFormula d) : OrderedPolynomialFormula d :=
  (impl f g).conj (impl g f)

private theorem holds_sameTruth {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (f g : OrderedPolynomialFormula d) (x : Fin d → K) :
    (sameTruth f g).holds x ↔ (f.holds x ↔ g.holds x) := by
  simp only [sameTruth, holds, holds_impl, iff_iff_implies_and_implies]

/-- Each upper component meets the lower set in one whole lower
component. The argument selects an arbitrary point of that trace. -/
noncomputable def componentCompatibilityFormula
    {upper lower : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (L : UniformDefinableConnectedCover.{u} lower) :
    OrderedPolynomialFormula m :=
  let xBlock := originalIndex (m + n) n
  let param₂ := xBlock ∘ originalIndex m n
  let pointY := prependedIndex (m + n) n
  let lowerY := lower.rename (prependVector param₂ n pointY)
  let xy := originalIndex (m + n + n) n
  let param₃ := xy ∘ param₂
  let pointX := xy ∘ xBlock ∘ prependedIndex m n
  let pointY' := xy ∘ pointY
  let pointZ := prependedIndex (m + n + n) n
  let pmz := prependVector param₃ n pointZ
  let upXZ := U.componentFormula.rename (prependVector (prependVector param₃ n pointX) n pointZ)
  let lowYZ := L.componentFormula.rename (prependVector (prependVector param₃ n pointY') n pointZ)
  let lowZ := lower.rename pmz
  .forallBlock n (impl upper (.existsBlock n (.conj lowerY (.conj U.componentFormula
    (.forallBlock n (sameTruth lowYZ (.conj lowZ upXZ)))))))

/-- The nested-component formula directly describes its intended intersections. -/
theorem holds_componentCompatibilityFormula {K : Type u} [Field K] [LinearOrder K]
    {upper lower : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (L : UniformDefinableConnectedCover.{u} lower)
    (c : Fin m → K) :
    (componentCompatibilityFormula U L).holds c ↔
      ∀ x : Fin n → K, upper.holds (prependVector c n x) →
        ∃ y : Fin n → K, lower.holds (prependVector c n y) ∧
          U.componentFormula.holds (prependVector (prependVector c n x) n y) ∧
          ∀ z : Fin n → K, L.componentFormula.holds (prependVector (prependVector c n y) n z) ↔
            lower.holds (prependVector c n z) ∧ U.componentFormula.holds (prependVector
              (prependVector c n x) n z) := by
  let xBlock := originalIndex (m + n) n
  let param₂ := xBlock ∘ originalIndex m n
  let pointY := prependedIndex (m + n) n
  let xy := originalIndex (m + n + n) n
  let param₃ := xy ∘ param₂
  let pointX := xy ∘ xBlock ∘ prependedIndex m n
  let pointY' := xy ∘ pointY
  let pointZ := prependedIndex (m + n + n) n
  let env₂ (x y : Fin n → K) := prependVector (prependVector c n x) n y
  let env₃ (x y z : Fin n → K) := prependVector (env₂ x y) n z
  have hparam₂ (x y : Fin n → K) : env₂ x y ∘ param₂ = c := by
    funext i
    simp [env₂, param₂, xBlock, Function.comp_apply]
  have hY (x y : Fin n → K) : env₂ x y ∘ pointY = y := funext fun i => prependVector_prependedIndex
    _ _ _ _
  have hxy (x y z : Fin n → K) : env₃ x y z ∘ xy = env₂ x y :=
    funext fun i => prependVector_originalIndex _ _ _ _
  have hparam₃ (x y z : Fin n → K) : env₃ x y z ∘ param₃ = c := by
    rw [show param₃ = xy ∘ param₂ from rfl, ← Function.comp_assoc, hxy, hparam₂]
  have hX (x y z : Fin n → K) : env₃ x y z ∘ pointX = x := by
    funext i
    simp [env₃, env₂, pointX, xy, xBlock, Function.comp_apply]
  have hY' (x y z : Fin n → K) : env₃ x y z ∘ pointY' = y := by
    rw [show pointY' = xy ∘ pointY from rfl, ← Function.comp_assoc, hxy, hY]
  have hZ (x y z : Fin n → K) : env₃ x y z ∘ pointZ = z := funext fun i =>
    prependVector_prependedIndex _ _ _ _
  unfold componentCompatibilityFormula
  simp only [holds_forallBlock, holds_impl, holds_existsBlock, holds_sameTruth,
    holds, rename_holds, ← prependVector_comp]
  apply forall_congr'
  intro x
  refine imp_congr_right fun _ => exists_congr fun y => ?_
  simp only [env₂, param₂, xBlock, pointY] at hparam₂ hY
  rw [hparam₂, hY]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall_congr'
  intro z
  simp only [env₃, env₂, param₂, xBlock, pointY, param₃, xy, pointX, pointY', pointZ]
    at hparam₃ hX hY' hZ
  rw [hparam₃, hX, hY', hZ]

end RealAlgebraicSets
