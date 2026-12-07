import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # Static branch selection in compact schedule directories -/

namespace RelativizedClasses.LayerDirectory

open Complexity

/-- A shape predicate selects the schedule, including its dimensions and each wire address. -/
theorem ite {p : List Bool → Prop} [DecidablePred p] (hp : FPPred p)
    {a b : List Bool → LayerSchedule} (ha : LayerDirectory a) (hb : LayerDirectory b) :
    LayerDirectory (fun x => if p x then a x else b x) := by
  have field (f : LayerSchedule → ℕ) (h₁ : DirectoryNat (fun x => f (a x)))
      (h₂ : DirectoryNat (fun x => f (b x))) :
      DirectoryNat (fun x => f (if p x then a x else b x)) :=
    (DirectoryNat.branch hp h₁ h₂).congr fun x => by by_cases h : p x <;> simp only [h,
      ite_true, ite_false]
  refine ⟨field LayerSchedule.literalCount ha.literalCount hb.literalCount,
    field LayerSchedule.resultCount ha.resultCount hb.resultCount,
    field LayerSchedule.depth ha.depth hb.depth, field LayerSchedule.width ha.width hb.width, ?_⟩
  intro shape layer wire hs hl hw
  have h := DirectoryGate.branch (hp.comp hs) (ha.router hs hl hw) (hb.router hs hl hw)
  have he : (fun x => if p (shape x) then (a (shape x)).gate (layer x) (wire x)
      else (b (shape x)).gate (layer x) (wire x)) =
    (fun x => (if p (shape x) then a (shape x) else b (shape x)).gate (layer x) (wire x)) := by
    funext x
    by_cases hc : p (shape x) <;> simp only [hc, ite_true, ite_false]
  exact he ▸ h

end RelativizedClasses.LayerDirectory
