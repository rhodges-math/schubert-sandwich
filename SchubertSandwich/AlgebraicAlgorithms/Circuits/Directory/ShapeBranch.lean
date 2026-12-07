import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # Selecting a layer schedule with a short input test -/

namespace RelativizedClasses.LayerDirectory

open Complexity

/-- A directory may select either schedule with a polynomial-time test on the shape. -/
theorem branch {P : List Bool → Prop} [DecidablePred P] {yes no : List Bool → LayerSchedule}
    (test : FPPred P) (hy : LayerDirectory yes) (hn : LayerDirectory no) :
    LayerDirectory (fun shape => if P shape then yes shape else no shape) := by
  have select (field : LayerSchedule → ℕ) (a : DirectoryNat (field ∘ yes))
      (b : DirectoryNat (field ∘ no)) :
      DirectoryNat (fun shape => field (if P shape then yes shape else no shape)) :=
    (DirectoryNat.branch test a b).congr fun shape => by
      by_cases h : P shape <;> simp [h]
  refine ⟨select _ hy.literalCount hn.literalCount, select _ hy.resultCount hn.resultCount,
    select _ hy.depth hn.depth, select _ hy.width hn.width, ?_⟩
  intro shape layer wire hs hl hw
  exact (DirectoryGate.branch (test.comp hs) (hy.router hs hl hw) (hn.router hs hl hw)).equal
    fun x => by by_cases h : P (shape x) <;> simp [h]

end RelativizedClasses.LayerDirectory
