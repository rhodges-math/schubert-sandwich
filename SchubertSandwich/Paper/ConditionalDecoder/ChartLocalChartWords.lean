import SchubertSandwich.Paper.ConditionalDecoder.ChartDiskEntryWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartCoordinateWords

/-! # Resolve the free-coordinate addresses of chart factors -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses

/-- The chart radius at a fixed face is constant, and elsewhere has one free coordinate. -/
def chartRadialWords (coordinates : ℕ) (face : Option (ℕ × Bool)) (i : ℕ) :
    List Bool × List Bool :=
  if face.any (fun a => i == a.1) then
    (chartLiteralWord (chartRationalWord (if face.any Prod.snd then 0 else 1)),
      chartLiteralWord (chartRationalWord (if face.any Prod.snd then 1 else 0)))
  else
    radialFactorWords coordinates (chartVariableWord (chartFreeIndex (face.map Prod.fst) i))

/-- A chart angle is always free and uses its designated semicircle. -/
def chartAngularWords (coordinates : ℕ) (face : Option ℕ) (i : ℕ) (negative : Bool) :
    List Bool × List Bool :=
  phaseFactorWords coordinates negative (chartVariableWord (chartFreeIndex face i))

/-- The numeric chart index maps to the same free coordinate as the symbolic phase. -/
theorem chartAngularWords_spec {n : ℕ} (c : TargetChart n) (i : Fin (2 * (n * n)))
    (hi : ¬i.val < n * (n - 1)) :
    chartAngularWords c.freeCount (c.face.map (fun f => f.1.val.val)) i.val (c.negative i) =
      ((chartPhaseExpr c i hi).1.chartWord (fun x => (c.freeOrder x).val),
        (chartPhaseExpr c i hi).2.chartWord (fun x => (c.freeOrder x).val)) := by
  have hf : ∀ f ∈ c.face, i ≠ f.1.val := by
    rintro f _ rfl
    exact hi f.1.property
  let a : c.Free := ⟨i, hf⟩
  unfold chartAngularWords
  rw [show chartFreeIndex (c.face.map (fun f => f.1.val.val)) i.val = (c.freeOrder a).val from
    chartFreeIndex_spec c a]
  exact phaseFactorWords_spec _ _ (fun j => (c.freeOrder j).isLt) (c.negative i) a

/-- Both angle words are polynomial-time functions of the brief chart fields. -/
theorem chartAngularWords_mem_FP {C I F : List Bool → List Bool} (hc : C ∈ FP) (hi : I ∈ FP)
    (hf : F ∈ FP)
    {hasFace negative : List Bool → Prop} [DecidablePred hasFace] [DecidablePred negative]
    (hp : FPPred hasFace) (hn : FPPred negative) :
    let raw := fun x => chartAngularWords (Nat.fromBitsLE (C x))
      (if hasFace x then some (Nat.fromBitsLE (F x)) else none) (Nat.fromBitsLE (I x)) (decide
        (negative x))
    ((fun x => (raw x).1) ∈ FP) ∧ ((fun x => (raw x).2) ∈ FP) := by
  have bits := chartFreeIndex_bits_mem_FP hi hf hp
  have hvar := chartVariableWord_mem_FP bits
  simpa only [Nat.fromBitsLE_bits, chartAngularWords] using phaseFactorWords_mem_FP hc hvar hn

/-- The fixed radial face uses the exact constant for its lower or upper endpoint. -/
theorem chartRadialWords_at_fixed (coordinates i : ℕ) (upper : Bool) :
    chartRadialWords coordinates (some (i, upper)) i =
      (chartLiteralWord (chartRationalWord (if upper then 0 else 1)),
        chartLiteralWord (chartRationalWord (if upper then 1 else 0))) := by
  simp [chartRadialWords]

/-- A free radial index uses the usual two rational templates in the translated coordinate. -/
theorem chartRadialWords_at_free (coordinates i : ℕ) (face : Option (ℕ × Bool))
    (h : ∀ a ∈ face, i ≠ a.1) :
    chartRadialWords coordinates face i =
      radialFactorWords coordinates (chartVariableWord (chartFreeIndex (face.map Prod.fst) i)) := by
  cases face with
  | none => rfl
  | some a =>
    have ha := h a (by simp)
    simp [chartRadialWords, ha]

private theorem sameBinaryIndex_fpPred {I F : List Bool → List Bool} (hi : I ∈ FP) (hf : F ∈ FP) :
    FPPred (fun x => Nat.fromBitsLE (I x) = Nat.fromBitsLE (F x)) :=
  ((binaryAddressLt_fpPred hi hf).not.and (binaryAddressLt_fpPred hf hi).not).of_iff (fun _ =>
    by omega)

/-- The radial writer uses one address test and a bounded local arithmetic template. -/
theorem chartRadialWords_mem_FP {C I F : List Bool → List Bool} (hc : C ∈ FP) (hi : I ∈ FP)
    (hf : F ∈ FP)
    {hasFace upper : List Bool → Prop} [DecidablePred hasFace] [DecidablePred upper]
    (hp : FPPred hasFace) (hu : FPPred upper) :
    let raw := fun x => chartRadialWords (Nat.fromBitsLE (C x))
      (if hasFace x then some (Nat.fromBitsLE (F x), decide (upper x)) else none) (Nat.fromBitsLE
        (I x))
    ((fun x => (raw x).1) ∈ FP) ∧ ((fun x => (raw x).2) ∈ FP) := by
  dsimp only
  let zero := chartLiteralWord (chartRationalWord 0)
  let one := chartLiteralWord (chartRationalWord 1)
  have indices := chartFreeIndex_bits_mem_FP hi hf hp
  have localVar := chartVariableWord_mem_FP indices
  obtain ⟨hw₁, hw₂⟩ := radialFactorWords_mem_FP hc localVar
  have hfixed := hp.and (sameBinaryIndex_fpPred hi hf)
  have low := FPPred.ite_mem_FP hu (constFn_mem_FP zero) (constFn_mem_FP one)
  have high := FPPred.ite_mem_FP hu (constFn_mem_FP one) (constFn_mem_FP zero)
  refine ⟨mem_FP_of_eq (FPPred.ite_mem_FP hfixed low hw₁) (fun x => ?_),
    mem_FP_of_eq (FPPred.ite_mem_FP hfixed high hw₂) (fun x => ?_)⟩
  all_goals
    by_cases he : hasFace x
    · by_cases hs : Nat.fromBitsLE (I x) = Nat.fromBitsLE (F x)
      · by_cases hsign : upper x <;>
          simp [he, hs, hsign, chartRadialWords_at_fixed, zero, one]
      · simp [he, hs, chartRadialWords, Nat.fromBitsLE_bits]
    · simp [he, chartRadialWords, Nat.fromBitsLE_bits]

/-- The radial template agrees with the chart's symbolic radius on the full chart and either
face. -/
theorem chartRadialWords_spec {n : ℕ} (c : TargetChart n) (i : Fin (2 * (n * n))) :
    let e := (Sandwich.radialFactors) c i
    let index := fun j : c.Free => (c.freeOrder j).val
    chartRadialWords c.freeCount (c.face.map (fun f => (f.1.val.val, f.2))) i.val =
      (e.1.chartWord index, e.2.chartWord index) := by
  classical
  dsimp only
  rw [show (Sandwich.radialFactors) c i =
    (if h : ∀ f ∈ c.face, i ≠ f.1.val then radialWireExpr ⟨i, h⟩
      else if c.face.any Prod.snd then (.literal 0, .literal 1) else (.literal 1,
        .literal 0)) from rfl]
  by_cases h : ∀ f ∈ c.face, i ≠ f.1.val
  · have hraw : ∀ a ∈ c.face.map (fun f => (f.1.val.val, f.2)), i.val ≠ a.1 := by
      intro a ha he
      cases hf : c.face with
      | none => simp [hf] at ha
      | some f =>
        have hr : (f.1.val.val, f.2) = a := by simpa [hf] using ha
        exact h f (by simp [hf]) (Fin.ext (by simpa [← hr] using he))
    rw [dite_eq_left h, chartRadialWords_at_free _ _ _ hraw]
    let a : c.Free := ⟨i, h⟩
    have hmap : (c.face.map (fun f => (f.1.val.val, f.2))).map Prod.fst =
        c.face.map (fun f => f.1.val.val) := by cases c.face <;> rfl
    rw [hmap, show chartFreeIndex (c.face.map (fun f => f.1.val.val)) i.val = (c.freeOrder a).val
      from chartFreeIndex_spec c a]
    exact radialFactorWords_spec _ _ (fun j => (c.freeOrder j).isLt) a
  · rw [dite_eq_right h]
    cases hf : c.face with
    | none => simp [hf] at h
    | some f =>
      have hi : i = f.1.val := by
        by_contra hn
        apply h
        intro a ha
        have hr : f = a := by simpa [hf] using ha
        simpa only [← hr] using hn
      subst i
      cases hside : f.2 <;>
        simp [hside, chartRadialWords_at_fixed]
      all_goals exact ⟨chartLiteralWord_eq_expr _ _, chartLiteralWord_eq_expr _ _⟩

end Sandwich
