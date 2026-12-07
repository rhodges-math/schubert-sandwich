import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RoutedLayerStages

/-! # Resource bounds for a fixed sequence of routed parallel stages -/

namespace RelativizedClasses

private theorem sum_stageDepth_le (stages : List RoutedLayerStage) (packet : List Bool)
    (cap : ℕ) (bound : ∀ stage ∈ stages, (stage.schedule packet).depth ≤ cap) :
    (stages.map fun stage => 1 + (stage.schedule packet).depth).sum ≤ stages.length *
      (1 + cap) := by
  induction stages with
  | nil => simp
  | cons stage stages ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    calc
      _ ≤ (1 + cap) + stages.length * (1 + cap) := Nat.add_le_add
        (Nat.add_le_add_left (bound stage List.mem_cons_self) 1)
        (ih (fun s hs => bound s (List.mem_cons_of_mem stage hs)))
      _ = _ := Nat.add_comm _ _

end RelativizedClasses
