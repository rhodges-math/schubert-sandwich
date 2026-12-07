import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.GridDirectories

/-! # The compact directory of the full determinant circuit -/

namespace PolynomialSystems.Berkowitz

open Complexity RelativizedClasses

private theorem coefficientBankRouter {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    DirectoryRouter (fun x _ wire => toeplitzBankRoute (q x) (n x) wire) := by
  intro shape layer wire hf _ hw
  let q' := hq.comp hf
  let n' := hn.comp hf
  let W := (flatMatrixProductDirectory hq).width.comp hf
  let factor := hw.div W
  exact matrixOperandGate_directory q' (hw.mod W)
    (fun x => toeplitzFactorGate (q (shape x)) (n (shape x)) (wire x / (flatMatrixProduct (q
      (shape x))).width))
    (fun hi hj hb => toeplitzFactorGate_directory q' n' factor hi hj hb)

/-- The full bank of reversed characteristic coefficients has a compact directory. -/
theorem berkowitzCoefficientDirectory {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    LayerDirectory (fun x => berkowitzCoefficientBank (q x) (n x)) :=
  (columnGridDirectory hq hn).routeInto (matrixProductBankDirectory hq hq)
    (coefficientBankRouter hq hn)

private theorem determinantReadRouter {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    DirectoryRouter (fun x _ wire => determinantReadGate (q x) (n x) wire) := by
  intro shape layer wire hf _ hw
  let N := (DirectoryNat.twoPow hq).comp hf
  let B := (hn.comp hf).mul N |>.mul N
  have he : FPPred (fun x => Even (n (shape x))) :=
    (((hn.comp hf).mod (DirectoryNat.constant 2)).eq (DirectoryNat.constant 0)).of_iff
      (fun _ => (even_iff_two_dvd.trans Nat.dvd_iff_mod_eq_zero).symm)
  exact .branch he (.copy (B.add hw))
    (.branch (hw.lt N) (DirectoryGate.constant false) (.copy (B.add (hw.sub N))))

private theorem directory_ite {s t : List Bool → LayerSchedule} (hs : LayerDirectory s)
    (ht : LayerDirectory t) {p : List Bool → Prop} [DecidablePred p] (hp : FPPred p) :
    LayerDirectory (fun x => if p x then s x else t x) := by
  have field (f : LayerSchedule → ℕ) (hS : DirectoryNat (fun x => f (s x)))
      (hT : DirectoryNat (fun x => f (t x))) : DirectoryNat (fun x => f (if p x then s x
        else t x)) :=
    (mem_FP_of_eq (FPPred.ite_mem_FP hp hS hT) fun x => by by_cases h : p x <;> simp [h])
  refine ⟨field _ hs.literalCount ht.literalCount, field _ hs.resultCount ht.resultCount,
    field _ hs.depth ht.depth, field _ hs.width ht.width, ?_⟩
  intro shape layer wire hf hl hw
  exact (DirectoryGate.branch (hp.comp hf) (hs.router hf hl hw) (ht.router hf hl hw)).equal
    (fun x => by by_cases h : p (shape x) <;> simp [h])

/-- Each address is decoded without expanding the determinant circuit. -/
theorem berkowitzDeterminantDirectory {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    LayerDirectory (fun x => berkowitzDeterminantSchedule (q x) (n x)) := by
  have he : FPPred (fun x => Even (n x)) :=
    ((hn.mod (DirectoryNat.constant 2)).eq (DirectoryNat.constant 0)).of_iff
      (fun _ => (even_iff_two_dvd.trans Nat.dvd_iff_mod_eq_zero).symm)
  exact (berkowitzCoefficientDirectory hq hn).routeInto
    (directory_ite (LayerDirectory.source (DirectoryNat.twoPow hq)) (wordSubtractDirectory hq) he)
    (determinantReadRouter hq hn)

end PolynomialSystems.Berkowitz
