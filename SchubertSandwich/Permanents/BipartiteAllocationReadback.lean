import SchubertSandwich.Permanents.BipartiteAllocationFields
import SchubertSandwich.Permanents.SignBalancedAddresses
import SchubertSandwich.Permanents.OrientationNumbering

/-! # Exact numbering in the padded bipartite graph -/

namespace Permanents

/-- The normalized records return the endpoints and targets of their ordered padded graph. -/
theorem bipartiteAllocation_readback {l r e : ℕ} (s : ℕ)
    (left : Fin e → Fin l) (right : Fin e → Fin r) (bLeft : Fin l → ℕ) (bRight : Fin r → ℕ)
    (a b u v : ℕ → ℕ)
    (ha : ∀ i : Fin e, a i.val = (left i).val)
    (hb : ∀ i : Fin e, b i.val = (right i).val)
    (hu : ∀ i : Fin l, u i.val = bLeft i)
    (hv : ∀ i : Fin r, v i.val = bRight i) :
    let δ := allocationParityPad l u
    let fields := bipartiteAllocationFields s l r e a b u v
    let number := signBalancedVertexNumbering (δ := δ) (Equiv.refl (Fin l)) (Equiv.refl (Fin r))
    let label := signBalancedEdgeNumbering (δ := δ) (Equiv.refl (Fin e))
    let ends := numberedEndpoints number label (signBalancedEndpoints left right)
    let target := signBalancedTarget bLeft bRight ∘ number.symm
    (∀ i : Fin fields.edges, fields.first i.val = (ends i).1.val) ∧
    (∀ i : Fin fields.edges, fields.last i.val = (ends i).2.val) ∧
    (∀ i : Fin fields.vertices, fields.target i.val = target i) := by
  let δ := allocationParityPad l u
  let fields := bipartiteAllocationFields s l r e a b u v
  let number := signBalancedVertexNumbering (δ := δ) (Equiv.refl (Fin l)) (Equiv.refl (Fin r))
  let label := signBalancedEdgeNumbering (δ := δ) (Equiv.refl (Fin e))
  let edges := signBalancedEndpoints (δ := δ) left right
  let demand := signBalancedTarget (δ := δ) bLeft bRight
  let ends := numberedEndpoints number label edges
  let targets := demand ∘ number.symm
  have hleft (i : Fin fields.edges) : fields.first i.val = (ends i).1.val := by
    obtain ⟨k, rfl⟩ := label.surjective i
    rcases k with j | j
    · simp only [fields, bipartiteAllocationFields, label, signBalancedAddress_oldEdge,
        Equiv.refl_apply, ite_eq_left j.isLt, ha, ends, numberedEndpoints_at, edges,
        signBalancedEndpoints, bipartiteEndpoints, Sum.map_inl, number,
        signBalancedAddress_oldLeft]
    · have hn : ¬ e + j.val < e := by omega
      simp only [fields, bipartiteAllocationFields, label, signBalancedAddress_newEdge,
        ite_eq_right hn, Nat.add_sub_cancel_left, ends, numberedEndpoints_at, edges,
        signBalancedEndpoints, bipartiteEndpoints, Sum.map_inr, id_eq, number,
        signBalancedAddress_newLeft]
  have hright (i : Fin fields.edges) : fields.last i.val = (ends i).2.val := by
    obtain ⟨k, rfl⟩ := label.surjective i
    rcases k with j | j
    · simp only [fields, bipartiteAllocationFields, label, signBalancedAddress_oldEdge,
        Equiv.refl_apply, ite_eq_left j.isLt, hb, ends, numberedEndpoints_at, edges,
        signBalancedEndpoints, bipartiteEndpoints, Sum.map_inl, number,
        signBalancedAddress_oldRight, δ]
    · have hn : ¬ e + j.val < e := by omega
      simp only [fields, bipartiteAllocationFields, label, signBalancedAddress_newEdge,
        ite_eq_right hn, Nat.add_sub_cancel_left, ends, numberedEndpoints_at, edges,
        signBalancedEndpoints, bipartiteEndpoints, Sum.map_inr, id_eq, number,
        signBalancedAddress_newRight, δ, Nat.add_assoc]
  have htarget (i : Fin fields.vertices) : fields.target i.val = targets i := by
    obtain ⟨k, rfl⟩ := number.surjective i
    change fields.target (number k).val = targets (number k)
    simp only [targets, Function.comp_apply, Equiv.symm_apply_apply]
    rcases k with (i | j) | (i | j)
    · simp only [number, signBalancedAddress_oldLeft, Equiv.refl_apply, fields,
        bipartiteAllocationFields, ite_eq_left i.isLt, hu, demand, signBalancedTarget, Sum.elim_inl]
    · have ha : ¬ l + j.val < l := by omega
      have hb : l + j.val < l + δ := by omega
      simp only [number, signBalancedAddress_newLeft, fields, bipartiteAllocationFields,
        ite_eq_right ha, ite_eq_left hb, demand, signBalancedTarget, Sum.elim_inl, Sum.elim_inr, δ]
    · have ha : ¬ l + δ + i.val < l := by omega
      have hb : ¬ l + δ + i.val < l + δ := by omega
      have hc : l + δ + i.val < l + δ + r := by omega
      simp only [number, signBalancedAddress_oldRight, Equiv.refl_apply, fields,
        bipartiteAllocationFields, ite_eq_right ha, ite_eq_right hb, ite_eq_left hc,
        Nat.add_sub_cancel_left, hv, demand, signBalancedTarget, Sum.elim_inr, Sum.elim_inl, δ]
    · have ha : ¬ l + δ + r + j.val < l := by omega
      have hb : ¬ l + δ + r + j.val < l + δ := by omega
      have hc : ¬ l + δ + r + j.val < l + δ + r := by omega
      simp only [number, signBalancedAddress_newRight, fields, bipartiteAllocationFields,
        ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, demand, signBalancedTarget,
        Sum.elim_inr, δ]
  exact ⟨hleft, hright, htarget⟩

end Permanents
