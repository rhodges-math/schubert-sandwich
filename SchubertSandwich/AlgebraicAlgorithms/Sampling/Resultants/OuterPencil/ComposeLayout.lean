import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.OuterResultantRoute
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.PurePencilWords

/-! # Arithmetic layout for the outer resultant of a stationarity polynomial -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The outer pure-power deformation feeds the resultant over the two parameters and base. -/
noncomputable abbrev outerPencilResultantSchedule
    (S : LayerSchedule) (q n b base degree sampleBits : ℕ) : LayerSchedule :=
  let count := base ^ (n + 1 + (b + 2))
  let width := integerGridDeterminantWidth count sampleBits
  outerResultantSchedule (outerPencilBank S q n base (outerPurePencilGate q n base degree))
    q n base (degree - 1) count width

/-- Both the gradient coefficient addresses and the determinant directory are compact. -/
theorem outerPencilResultantDirectory {S : List Bool → LayerSchedule}
    {q n b base degree sampleBits : List Bool → ℕ} (hS : LayerDirectory S)
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hBase : DirectoryNat base)
    (hDegree : DirectoryNat degree) (hBits : DirectoryNat sampleBits) :
    LayerDirectory (fun x => outerPencilResultantSchedule (S x) (q x) (n x) (b x)
      (base x) (degree x) (sampleBits x)) := by
  let count := hBase.powUnary ((hn.add (.const 1)).add (hb.add (.const 2)))
  let width := ((count.add (count.mul count)).add hBits).mul count
  have hPencil := outerPencilBank_directory hS hq hn hBase
    (perturbation := fun x => outerPurePencilGate (q x) (n x) (base x) (degree x))
    (fun hs hp ha hi => outerPurePencilGate_directory
      (hq.comp hs) (hn.comp hs) (hBase.comp hs) (hDegree.comp hs) hp ha hi)
  exact outerResultantDirectory hPencil hq hn hBase (hDegree.sub (.constant 1)) count width

end RelativizedClasses
