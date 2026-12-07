import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.Run

/-! # Radix addresses for the four projection degrees -/

namespace RelativizedClasses

open Complexity

/-- A joint arm has a real degree pair in the high digits and the imaginary pair in the low
digits. -/
def neffJointDegreeDigits (e slot : ℕ) : NeffJointProjectionDegrees :=
  let side := 2 ^ e
  let pair := 2 ^ (e + e)
  ⟨slot / pair / side, slot / pair % side, slot % pair / side, slot % pair % side⟩

/-- Pack the degree tuple in real-then-imaginary, raw-then-normalized order. -/
def neffJointDegreeIndex (e : ℕ) (d : NeffJointProjectionDegrees) : ℕ :=
  let side := 2 ^ e
  let pair := 2 ^ (e + e)
  (d.realDegree * side + d.realFactorDegree) * pair + (d.imagDegree * side + d.imagFactorDegree)

/-- The four degrees are read by division and remainder with compact radices. -/
theorem neffJointDegreeDigits_directory {e slot : List Bool → ℕ} (he : UnaryFn e)
    (hs : DirectoryNat slot) :
    NeffJointProjectionDegreeDirectory (fun x => neffJointDegreeDigits (e x) (slot x)) := by
  let side := DirectoryNat.twoPow he
  let pair := DirectoryNat.twoPow (he.add he)
  let r := hs.div pair
  let i := hs.mod pair
  exact ⟨r.div side, r.mod side, i.div side, i.mod side⟩

/-- The clamp used by padded circuits is computed directly on their compact slot address. -/
theorem neffJointDegreeDigits_clamp_directory {e slot cap : List Bool → ℕ}
    (he : UnaryFn e) (hs : DirectoryNat slot) (hc : DirectoryNat cap) :
    NeffJointProjectionDegreeDirectory (fun x => (neffJointDegreeDigits (e x) (slot x)).clamp
      (cap x)) :=
  neffDegrees_clamp_directory (neffJointDegreeDigits_directory he hs) hc

private theorem joinDigits_div_mod (n base : ℕ) : n / base * base + n % base = n := by
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- A tuple reader is injective on slot addresses. -/
theorem neffJointDegreeIndex_decode (e slot : ℕ) :
    neffJointDegreeIndex e (neffJointDegreeDigits e slot) = slot := by
  unfold neffJointDegreeIndex neffJointDegreeDigits
  dsimp only
  rw [joinDigits_div_mod, joinDigits_div_mod, joinDigits_div_mod]

/-- An in-cap tuple has a slot in the four-digit padded bank. -/
theorem neffJointDegreeIndex_lt {e cap : ℕ} (hc : cap < 2 ^ e) {d : NeffJointProjectionDegrees}
    (hd : d.Bounded cap) : neffJointDegreeIndex e d < 2 ^ (4 * e) := by
  let dr : Fin (2 ^ e) := ⟨d.realDegree, hd.1.trans_lt hc⟩
  let nr : Fin (2 ^ e) := ⟨d.realFactorDegree, hd.2.1.trans_lt hc⟩
  let di : Fin (2 ^ e) := ⟨d.imagDegree, hd.2.2.1.trans_lt hc⟩
  let ni : Fin (2 ^ e) := ⟨d.imagFactorDegree, hd.2.2.2.trans_lt hc⟩
  let r := neffProjectionDispatchIndex dr nr
  let i := neffProjectionDispatchIndex di ni
  rw [show 4 * e = (e + e) + (e + e) by omega, pow_add]
  exact block_address_lt r i

/-- Reading the designated slot recovers all four in-cap degrees. -/
theorem neffJointDegreeDigits_index {e cap : ℕ} (hc : cap < 2 ^ e) {d : NeffJointProjectionDegrees}
    (hd : d.Bounded cap) : neffJointDegreeDigits e (neffJointDegreeIndex e d) = d := by
  let dr : Fin (2 ^ e) := ⟨d.realDegree, hd.1.trans_lt hc⟩
  let nr : Fin (2 ^ e) := ⟨d.realFactorDegree, hd.2.1.trans_lt hc⟩
  let di : Fin (2 ^ e) := ⟨d.imagDegree, hd.2.2.1.trans_lt hc⟩
  let ni : Fin (2 ^ e) := ⟨d.imagFactorDegree, hd.2.2.2.trans_lt hc⟩
  let r := neffProjectionDispatchIndex dr nr
  let i := neffProjectionDispatchIndex di ni
  have hIndex : neffJointDegreeIndex e d = r.val * 2 ^ (e + e) + i.val := rfl
  unfold neffJointDegreeDigits
  dsimp only
  rw [hIndex, block_address_div r i, block_address_mod r i]
  change (⟨(dr.val * 2 ^ e + nr.val) / 2 ^ e, (dr.val * 2 ^ e + nr.val) % 2 ^ e,
    (di.val * 2 ^ e + ni.val) / 2 ^ e, (di.val * 2 ^ e + ni.val) % 2 ^ e⟩
      : NeffJointProjectionDegrees) = d
  rw [block_address_div dr nr, block_address_mod dr nr, block_address_div di ni,
    block_address_mod di ni]

/-- The unique selected circuit's clamped tuple is the original tuple. -/
theorem neffJointDegreeDigits_clamp_index {e cap : ℕ} (hc : cap < 2 ^ e)
    {d : NeffJointProjectionDegrees}
    (hd : d.Bounded cap) : (neffJointDegreeDigits e (neffJointDegreeIndex e d)).clamp cap = d := by
  rw [neffJointDegreeDigits_index hc hd, NeffJointProjectionDegrees.clamp_eq hd]

end RelativizedClasses
