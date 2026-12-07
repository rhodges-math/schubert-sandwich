import SchubertSandwich.Paper.ConditionalDecoder.SlabLabelOrders

/-! # Arithmetic addresses for the seven slab atom cases -/

namespace Sandwich

/-- A signed or shared atom can be decoded from its ordinal and the three cardinalities. -/
inductive SlabAtomAddress where
  | gate (index : ℕ)
  | maximum (coordinate : ℕ) (negative : Bool)
  | offPivot (coordinate : ℕ)
  | box (coordinate : ℕ) (upper : Bool)
  | derivative (coordinate : ℕ) (upper : Bool)
  | bin (coordinate test : ℕ)
  | endpoint

/-- Decode the weak-inequality blocks and the final output atom. -/
def sharedSlabAtomAddress (free d pos : ℕ) : SlabAtomAddress :=
  if pos < free * 2 then .box (pos / 2) (pos % 2 = 1)
  else if pos < free * 2 + free * 2 then
    let j := pos - free * 2
    .derivative (j / 2) (j % 2 = 1)
  else if pos < free * 2 + (free * 2 + d * 3) then
    let j := pos - (free * 2 + free * 2)
    .bin (j / 3) (j % 3)
  else .endpoint

/-- The equations come first in signed blocks; the last atom is the free-output equation. -/
def slabAtomAddress (free gates d atom : ℕ) : SlabAtomAddress :=
  let equations := gates + (1 + d)
  let alternatives := d * 2 * equations
  if atom < alternatives then
    let pos := atom % equations
    let choice := atom / equations
    if pos < gates then .gate pos
    else if pos = gates then .maximum (choice / 2) (choice % 2 = 1)
    else .offPivot (pos - (gates + 1))
  else sharedSlabAtomAddress free d (atom - alternatives)

/-- The shared branch reads the position after the signed equations. -/
theorem slabAtomAddress_shared (free gates d p : ℕ) :
    slabAtomAddress free gates d (d * 2 * (gates + (1 + d)) + p) =
      sharedSlabAtomAddress free d p := by
  unfold slabAtomAddress
  dsimp only
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Unpack a semantic label into its numerical fields. -/
def slabAtomAddressOfLabel {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι) : TargetSlabAtomLabel p d → SlabAtomAddress
  | .inl (_, .inl g) => .gate g.val
  | .inl ((j, negative), .inr (.inl _)) => .maximum j.val negative
  | .inl (_, .inr (.inr j)) => .offPivot j.val
  | .inr (.inl (.inl (j, upper))) => .box (free j).val upper
  | .inr (.inl (.inr (.inl (j, upper)))) => .derivative (free j).val upper
  | .inr (.inl (.inr (.inr (j, test)))) => .bin j.val test.val
  | .inr (.inr _) => .endpoint

/-- The signed block uses a row-major index for the sign and equation. -/
theorem orderedSignedAtom_vals {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι) (i : Fin d × Bool) (j : Fin p.size ⊕ (Unit ⊕ Fin d)) :
    (slabAtomOrder free p (.inl (i, j))).val =
      (slabNormalOrder d i).val * (p.size + (1 + d)) + (slabEquationOrder p.size d j).val := by
  change (slabEquationOrder p.size d j).val + (p.size + (1 + d)) * (slabNormalOrder d i).val = _
  ac_rfl

/-- The shared block follows every alternative and ends with the output atom. -/
theorem orderedSharedAtom_vals {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι) (i : TargetSlabWeakIndex ι d ⊕ Unit) :
    (slabAtomOrder free p (.inr i)).val = d * 2 * (p.size + (1 + d)) +
      Sum.elim (fun j => (slabWeakOrder free d j).val) (fun _ => f * 2 + (f * 2 + d * 3)) i := by
  cases i <;> rfl

/-- The ordinal decoder follows the explicitly chosen block order. -/
theorem slabAtomAddress_spec {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι) (label : TargetSlabAtomLabel p d) :
    slabAtomAddress f p.size d (slabAtomOrder free p label).val = slabAtomAddressOfLabel free
      p label := by
  rcases label with ⟨sign, equation⟩ | shared
  · rw [orderedSignedAtom_vals]
    let equations := p.size + (1 + d)
    let c := slabNormalOrder d sign
    let e := slabEquationOrder p.size d equation
    have hlt : c.val * equations + e.val < d * 2 * equations := by
      calc
        _ < (c.val + 1) * equations := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left e.isLt _
        _ ≤ _ := Nat.mul_le_mul_right _ c.isLt
    have hreorder : c.val * equations + e.val = e.val + equations * c.val := by ac_rfl
    have hmod : (c.val * equations + e.val) % equations = e.val := by
      rw [hreorder, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.isLt]
    have hdiv : (c.val * equations + e.val) / equations = c.val := by
      rw [hreorder, Nat.add_mul_div_left _ _ (by dsimp [equations]; omega),
        Nat.div_eq_of_lt e.isLt, Nat.zero_add]
    change slabAtomAddress f p.size d (c.val * equations + e.val) = _
    unfold slabAtomAddress
    dsimp only [equations] at hlt hmod hdiv ⊢
    rw [ite_eq_left hlt, hmod, hdiv]
    rcases equation with k | (_ | k)
    · have hk : e.val = k.val := rfl
      simp [hk, k.isLt, slabAtomAddressOfLabel]
    · have hk : e.val = p.size := by cases ‹Unit›; rfl
      rcases sign with ⟨j, sign⟩
      cases sign
      · have hc : c.val = 2 * j.val := by
          change 0 + 2 * j.val = _
          exact Nat.zero_add _
        simp [hk, hc, slabAtomAddressOfLabel]
      · have hc : c.val = 1 + 2 * j.val := rfl
        simp [hk, hc, slabAtomAddressOfLabel]
        omega
    · have hk : e.val = p.size + (1 + k.val) := rfl
      simp [hk, slabAtomAddressOfLabel]
      omega
  · rw [orderedSharedAtom_vals]
    let i := Sum.elim (fun j => (slabWeakOrder free d j).val)
      (fun _ => f * 2 + (f * 2 + d * 3)) shared
    let a := d * 2 * (p.size + (1 + d))
    change slabAtomAddress f p.size d (a + i) = _
    rw [show slabAtomAddress f p.size d (a + i) = sharedSlabAtomAddress f d i from
      slabAtomAddress_shared f p.size d i]
    unfold sharedSlabAtomAddress
    rcases shared with ((⟨j, s⟩ | (⟨j, s⟩ | ⟨j, k⟩))) | fixed
    · have hi : i = (if s then 1 else 0) + 2 * (free j).val := by cases s <;> rfl
      have hj := (free j).isLt
      cases s <;> have hlt : i < f * 2 := by simp [hi]; omega
      all_goals rw [ite_eq_left hlt]; simp [hi, slabAtomAddressOfLabel] <;> omega
    · let j' := (free j).val * 2 + if s then 1 else 0
      have hi' : i = f * 2 + ((if s then 1 else 0) + 2 * (free j).val) := by cases s <;> rfl
      have hi : i = f * 2 + j' := by
        rw [hi']
        dsimp only [j']
        omega
      have hj := (free j).isLt
      have hlo : ¬i < f * 2 := by omega
      have hhi : i < f * 2 + f * 2 := by
        cases s <;> simp [hi, j']
        omega
      rw [ite_eq_right hlo, ite_eq_left hhi, hi, Nat.add_sub_cancel_left]
      cases s <;> simp [j', slabAtomAddressOfLabel]
      omega
    · let j' := j.val * 3 + k.val
      have hi : i = f * 2 + (f * 2 + j') := by
        change f * 2 + (f * 2 + (k.val + 3 * j.val)) = _
        dsimp only [j']
        omega
      have hj := j.isLt
      have hk := k.isLt
      have hlo : ¬i < f * 2 := by omega
      have hmid : ¬i < f * 2 + f * 2 := by omega
      have hhi : i < f * 2 + (f * 2 + d * 3) := by dsimp only [j'] at hi; omega
      have hsub : i - (f * 2 + f * 2) = j' := by omega
      rw [ite_eq_right hlo, ite_eq_right hmid, ite_eq_left hhi, hsub]
      have hj' : j' = k.val + 3 * j.val := by dsimp [j']; omega
      rw [hj']
      simp [slabAtomAddressOfLabel, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · have hi : i = f * 2 + (f * 2 + d * 3) := rfl
      have hlo : ¬i < f * 2 := by omega
      have hmid : ¬i < f * 2 + f * 2 := by omega
      have hhi : ¬i < f * 2 + (f * 2 + d * 3) := by omega
      rw [ite_eq_right hlo, ite_eq_right hmid, ite_eq_right hhi]
      rfl

end Sandwich
