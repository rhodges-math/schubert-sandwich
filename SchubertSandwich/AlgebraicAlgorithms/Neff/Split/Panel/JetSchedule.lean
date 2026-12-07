import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Products
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.ShiftSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.JetBounds
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.GeometricPowerSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.ProductCorrect

/-! # Compose the centered quotient jet on one contour panel -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q

private theorem routedEval {A B : LayerSchedule} (route : ℕ → AddressedGate)
    (input : Fin A.literalCount → Bool) (next : Fin B.literalCount → Bool)
    (load : (fun i : Fin B.literalCount => (route i.val).eval (A.contents input A.depth)) = next)
    (i : Fin B.resultCount) :
    (A.routeInto B route).circuit.eval input i = B.circuit.eval next i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, load, ← B.eval_eq_contents]

private theorem packedPairLoad {w : ℕ} {S : LayerSchedule}
    (input : Fin S.literalCount → Bool)
    (left right : Fin w → Bool)
    (l : ∀ i : Fin w, S.contents input S.depth i.val = left i)
    (r : ∀ i : Fin w, S.contents input S.depth (w + i.val) = right i) :
    (fun j : Fin (2 * w) => AddressedGate.eval (S.contents input S.depth) (.copy j.val)) =
      carryInputs left right := by
  funext j
  unfold AddressedGate.eval carryInputs
  by_cases hj : j.val < w
  · rw [dite_eq_left hj]
    exact l ⟨j.val, hj⟩
  · let i : Fin w := ⟨j.val - w, by have ht := j.isLt; omega⟩
    have e : j.val = w + i.val := by change j.val = w + (j.val - w); omega
    rw [dite_eq_right hj]
    change S.contents input S.depth j.val = right i
    rw [e]
    exact r i

/-- From [p, r], the numerator product is the first untouched record. -/
abbrev panelLeftProduct (q : ℕ) : LayerSchedule :=
  (bitSource (2 * W q)).routeInto (bitSource (W q)) AddressedGate.copy

/-- From [p, r], the other arm computes the geometric sum of 1 − r. -/
abbrev panelCorrectionPower (q order : ℕ) : LayerSchedule :=
  ((bitSource (2 * W q)).routeInto (polynomialOneMinusSchedule q)
    (fun j => .copy (W q + j))).routeInto (gaussianGeometricPowerSchedule q order)
      AddressedGate.copy

/-- Both arms run on the reciprocal products, followed by their polynomial product. -/
abbrev panelJetFromProducts (q order : ℕ) : LayerSchedule :=
  ((panelLeftProduct q).parallelPair (panelCorrectionPower q order)).routeInto
    (polynomialWithDenominatorProduct q) AddressedGate.copy

private theorem panelCorrectionPower_eval {q order : ℕ} (hq : 2 ≤ q) (ho : order < taylorBankHalf q)
    (p r : GaussianScaledPolynomial)
    (hr : order * r.numerator.natDegree < taylorBankHalf q) (i : Fin (W q)) :
    let R := (GaussianScaledPolynomial.constant (GaussianFraction.ofInt 1 0)).add r.neg
    (panelCorrectionPower q order).circuit.eval
      (carryInputs (scaledPolynomialRecordBits p) (scaledPolynomialRecordBits r)) i =
        scaledPolynomialRecordBits (R.powerSum order) i := by
  intro R
  let P := scaledPolynomialRecordBits (q := q) p
  let Q := scaledPolynomialRecordBits (q := q) r
  let S := bitSource (2 * W q)
  let C := polynomialOneMinusSchedule q
  let T := S.routeInto C (fun j => .copy (W q + j))
  let G := gaussianGeometricPowerSchedule q order
  have load : (fun j : Fin C.literalCount => (AddressedGate.copy (W q + j.val)).eval
      (S.contents (carryInputs P Q) 0)) = Q := funext (bitSource_carryInputs_second P Q)
  have H (j : Fin C.resultCount) :
      C.circuit.eval Q j = scaledPolynomialRecordBits R j := by
    have h := polynomialOneMinusSchedule_eval (r.numerator.map (gaussianWordReduction q))
      (r.denominator : ZMod (2 ^ (2 ^ q))) j
    refine h.trans ?_
    simp only [R, scaledPolynomialRecordBits, GaussianScaledPolynomial.one_add_neg_eq,
      Polynomial.map_sub,
      Polynomial.map_natCast, gaussianWordReduction, map_natCast]
  have e : (fun j : Fin G.literalCount => (AddressedGate.copy j.val).eval
      (T.contents (carryInputs P Q) T.depth)) = scaledPolynomialRecordBits R := by
    funext j
    have hj : j.val < W q := j.isLt
    let k : Fin T.resultCount := ⟨j.val, hj⟩
    have e1 := routedEval (A := S) (B := C) (fun j => AddressedGate.copy (W q + j)) (carryInputs
      P Q) Q load k
    rw [LayerSchedule.eval_eq_contents] at e1
    exact e1.trans (H k)
  refine (routedEval AddressedGate.copy _ _ e i).trans ?_
  exact gaussianGeometricPowerSchedule_eval hq ho R
    ((Nat.mul_le_mul_left _ (GaussianScaledPolynomial.one_add_neg_natDegree_le r)).trans_lt hr) i

/-- The exact jet has the reordered product prescribed by the rational panel. -/
theorem panelJetFromProducts_eval {q order : ℕ} (hq : 2 ≤ q) (ho : order < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (hr : order * r.numerator.natDegree < taylorBankHalf q)
    (i : Fin (W q)) :
    let R := (GaussianScaledPolynomial.constant (GaussianFraction.ofInt 1 0)).add r.neg
    (panelJetFromProducts q order).circuit.eval
      (carryInputs (scaledPolynomialRecordBits p) (scaledPolynomialRecordBits r)) i =
        scaledPolynomialRecordBits (p.mul (R.powerSum order)) i := by
  intro R
  let B := panelLeftProduct q
  let C := panelCorrectionPower q order
  let S := B.parallelPair C
  let A := bitSource (2 * W q)
  let P := scaledPolynomialRecordBits (q := q) p
  let Q := scaledPolynomialRecordBits (q := q) r
  let Q' := scaledPolynomialRecordBits (q := q) (R.powerSum order)
  let input := carryInputs P Q
  have l (j : Fin (W q)) : S.contents input S.depth j.val = P j := by
    have e := LayerSchedule.parallelPair_left (a := B) (b := C) rfl input j
    rw [LayerSchedule.eval_eq_contents] at e
    refine e.trans ?_
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
      AddressedGate.eval]
    exact bitSource_carryInputs_first P Q j
  have r (j : Fin (W q)) : S.contents input S.depth (W q + j.val) = Q' j := by
    have e := LayerSchedule.parallelPair_right (a := B) (b := C) rfl input j
    rw [LayerSchedule.eval_eq_contents] at e
    exact e.trans (panelCorrectionPower_eval hq ho p r hr j)
  refine (routedEval (A := S) (B := polynomialWithDenominatorProduct q) AddressedGate.copy input
    (carryInputs P Q') (packedPairLoad (S := S) input P Q' l r) i).trans ?_
  have h := polynomialWithDenominatorProduct_eval (p.numerator.map (gaussianWordReduction q))
    ((R.powerSum order).numerator.map (gaussianWordReduction q)) p.denominator (R.powerSum
      order).denominator i
  refine h.trans ?_
  simp only [scaledPolynomialRecordBits, GaussianScaledPolynomial.mul, Nat.cast_mul,
    Polynomial.map_mul]

/-- Shift both sides, compute the reciprocal products, then evaluate the geometric residual. -/
abbrev panelJetSchedule (q pDegree rDegree order : ℕ) : LayerSchedule :=
  LayerSchedule.routeInto
    ((panelShiftSchedule q pDegree rDegree).routeInto (panelReciprocalProducts q)
      AddressedGate.copy)
    (panelJetFromProducts q order) AddressedGate.copy

/-- The final polynomial word equals the original denominator-cleared Taylor jet coefficient by
coefficient. -/
theorem panelJetSchedule_eval {q pDegree rDegree order : ℕ} (hq : 2 ≤ q)
    (hP : pDegree < taylorBankHalf q) (hR : rDegree < taylorBankHalf q)
    (hO : order < taylorBankHalf q) (hdegree : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (x : GaussianFraction)
    (hp : p.numerator.natDegree ≤ pDegree) (hr : r.numerator.natDegree ≤ rDegree)
    (hc : 0 < ((r.taylorCommonDenominator x rDegree).readCoeff 0).squaredNumeratorNorm)
    (i : Fin (W q)) :
    (panelJetSchedule q pDegree rDegree order).circuit.eval (panelShiftInputs p r x) i =
      scaledPolynomialRecordBits (GaussianScaledPolynomial.panelJet p r x pDegree rDegree
        order) i := by
  let A := p.taylorCommonDenominator x pDegree
  let B := r.taylorCommonDenominator x rDegree
  let v := (B.readCoeff 0).inv
  let V := GaussianScaledPolynomial.constant v
  let C := panelShiftSchedule q pDegree rDegree
  let M := panelReciprocalProducts q
  let F := C.routeInto M AddressedGate.copy
  let Z := panelJetFromProducts q order
  let input := panelShiftInputs (q := q) p r x
  let pA := scaledPolynomialRecordBits (q := q) A
  let pB := scaledPolynomialRecordBits (q := q) B
  let J := scaledPolynomialRecordBits (q := q) (A.mul V)
  let K := scaledPolynomialRecordBits (q := q) (V.mul B)
  have load : (fun j : Fin M.literalCount => (AddressedGate.copy j.val).eval
      (C.contents input C.depth)) = carryInputs pA pB := by
    apply packedPairLoad (S := C) input pA pB
    · intro j
      exact (C.eval_eq_contents input (j.castLE (Nat.le_add_right _ _))).symm.trans
        (panelShiftSchedule_first hq hP p r x hp j)
    · intro j
      exact (C.eval_eq_contents input ⟨W q + j.val, Nat.add_lt_add_left j.isLt _⟩).symm.trans
        (panelShiftSchedule_second hq hR p r x hr j)
  have hthree : 3 ≤ 2 ^ q :=
    (by decide : 3 ≤ 2 ^ (2 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  have next : (fun j : Fin Z.literalCount => (AddressedGate.copy j.val).eval
      (F.contents input F.depth)) = carryInputs J K := by
    funext j
    have hj : j.val < 2 * W q := j.isLt
    let k : Fin F.resultCount := ⟨j.val, by change j.val < W q + W q; omega⟩
    have e1 := routedEval (A := C) (B := M) AddressedGate.copy input _ load k
    rw [LayerSchedule.eval_eq_contents] at e1
    have e2 := panelReciprocalProducts_load (q := q) hthree A B hc ⟨j.val, hj⟩
    change F.contents input F.depth j.val = carryInputs J K ⟨j.val, hj⟩
    refine e1.trans ?_
    exact e2
  refine (routedEval (A := F) (B := Z) AddressedGate.copy input (carryInputs J K) next i).trans ?_
  have hB := (GaussianScaledPolynomial.constant_mul_natDegree_le v B).trans
    (GaussianScaledPolynomial.taylorCommonDenominator_natDegree_le r x rDegree)
  exact panelJetFromProducts_eval hq hO (A.mul V) (V.mul B)
    ((Nat.mul_le_mul_left order hB).trans_lt hdegree) i

/-- The contour jet has a compact descriptor across all arithmetic stages. -/
theorem panelJetDirectory {q pDegree rDegree order : List Bool → ℕ} (hq : UnaryFn q)
    (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree) (ho : DirectoryNat order) :
    LayerDirectory (fun x => panelJetSchedule (q x) (pDegree x) (rDegree x) (order x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let w := ((c 2).mul (n.mul n)).add n
  let s := LayerDirectory.source ((c 2).mul w)
  have left : LayerDirectory (fun x => panelLeftProduct (q x)) :=
    s.routeInto (LayerDirectory.source w) (fun {_shape _layer _wire} _ _ h => .copy h)
  have correction : LayerDirectory (fun x => (bitSource (2 * W (q x))).routeInto
      (polynomialOneMinusSchedule (q x)) (fun j => .copy (W (q x) + j))) :=
    s.routeInto (polynomialOneMinusDirectory hq)
      (fun {_shape _layer _wire} hf _ hw => .copy ((w.comp hf).add hw))
  have g : LayerDirectory (fun x => panelCorrectionPower (q x) (order x)) :=
    correction.routeInto (gaussianGeometricPowerDirectory hq ho) (fun {_shape _layer _wire}
      _ _ h => .copy h)
  have pack : LayerDirectory (fun x => panelJetFromProducts (q x) (order x)) :=
    (left.parallelPair g).routeInto (polynomialDenominatorProductDirectory hq)
      (fun {_shape _layer _wire} _ _ h => .copy h)
  have shift := (panelShiftDirectory hq hp hr).routeInto (panelReciprocalProductsDirectory hq)
    (route := fun _ => AddressedGate.copy) (fun {_shape _layer _wire} _ _ h => DirectoryGate.copy h)
  exact shift.routeInto pack (fun {_shape _layer _wire} _ _ h => .copy h)

end RelativizedClasses