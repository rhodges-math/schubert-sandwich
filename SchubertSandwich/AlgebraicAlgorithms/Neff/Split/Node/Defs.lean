import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Interface
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchDegree
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchWord
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchSelect

/-! # The node schedule: flag mux, split arm, node arm, node child

* `factorSide`: word dispatch of `factor q d k r c m side` over the cone word `k` of the side;
* `splitArm`: record ++ selection, then found-bit select of the two factor sides;
* `nodeArm d`: `smallBranch` for `d ≤ 1`, the split arm otherwise (constant-flag word mux);
* `nodeChild`: degree dispatch over the node arms. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Route a constant flag, then the results of `A` and `B` (consecutive) into a word mux. -/
def flagMuxRoute (flag : Bool) (wire : ℕ) : AddressedGate :=
  if wire = 0 then .constant flag else .copy (wire - 1)

/-- Choose the results of `A` (flag set) or of `B`, both on the common input. -/
abbrev flagMux (A B : LayerSchedule) (n : ℕ) (flag : Bool) : LayerSchedule :=
  (A.parallelPair B).routeInto (wordMuxSchedule n) (flagMuxRoute flag)

/-- The output bits of the schedule multiplexer come from the schedule picked by the Boolean
flag. -/
theorem flagMux_contents (A B : LayerSchedule) (n : ℕ) (flag : Bool)
    (hBL : B.literalCount = A.literalCount) (hAR : A.resultCount = n) (hBR : B.resultCount = n)
    (input : Fin A.literalCount → Bool) (m : Fin n) :
    (flagMux A B n flag).contents input (flagMux A B n flag).depth m.val =
      if flag then A.contents input A.depth m.val
      else B.contents (input ∘ Fin.cast hBL) B.depth m.val := by
  rw [LayerSchedule.routeInto_contents]
  have hnext : (fun i : Fin (wordMuxSchedule n).literalCount =>
      (flagMuxRoute flag i.val).eval ((A.parallelPair B).contents input (A.parallelPair B).depth)) =
      wordMuxInputs flag (fun j : Fin n => A.contents input A.depth j.val)
        (fun j : Fin n => B.contents (input ∘ Fin.cast hBL) B.depth j.val) := by
    funext i
    have hi : i.val < 1 + 2 * n := i.isLt
    unfold flagMuxRoute wordMuxInputs
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, dite_eq_left h0]
      rfl
    · rw [ite_eq_right h0, dite_eq_right h0, AddressedGate.eval]
      by_cases h1 : i.val - 1 < n
      · rw [dite_eq_left h1]
        exact LayerSchedule.parallelPair_left_contents A B hBL input (by rw [hAR]; exact h1)
      · rw [dite_eq_right h1]
        have h2 : i.val - 1 - n < B.resultCount := by rw [hBR]; omega
        have e := LayerSchedule.parallelPair_right_contents A B hBL input h2
        rw [show A.resultCount + (i.val - 1 - n) = i.val - 1 by rw [hAR]; omega] at e
        exact e
  rw [hnext, ← LayerSchedule.eval_eq_contents (wordMuxSchedule n) _ m, wordMuxSchedule_eval]

/-- The offset of the cone word of a side within the selection output. -/
def coneOffset (q : ℕ) (side : Bool) : ℕ := 1 + 3 * 2 ^ q + (side.toNat + 1) * 2 ^ q

/-- One side's child record: dispatch over the cone word `k`. -/
abbrev factorSide (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule)
    (q d r c m : ℕ) (side : Bool) (Wf Df : ℕ) : LayerSchedule :=
  wordDispatch (fun k => factor q d k r c m side) q
    (scaledPolynomialRecordWidth q + neffSelectionWidth q)
    (scaledPolynomialRecordWidth q + coneOffset q side) Wf Df (scaledPolynomialRecordWidth q)

/-- The split arm at degree `d`: record ++ selection, then the found-bit select. -/
abbrev splitArm (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule)
    (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule)
    (q d r c m Wf Df : ℕ) : LayerSchedule :=
  (appendSchedule (select q d r c) (scaledPolynomialRecordWidth q)).routeInto
    (foundSelect (factorSide factor q d r c m false Wf Df) (factorSide factor q d r c m true Wf Df)
      (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)) q
      (scaledPolynomialRecordWidth q))
    AddressedGate.copy

/-- The node arm at degree `d`. -/
abbrev nodeArm (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule)
    (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule)
    (q d r c m Wf Df : ℕ) : LayerSchedule :=
  flagMux (smallBranch q) (splitArm select factor q d r c m Wf Df)
    (2 * scaledPolynomialRecordWidth q) (decide (d ≤ 1))

/-- The node child schedule. The factor bounds may depend on the degree. -/
abbrev nodeChild (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule)
    (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule)
    (q r c m : ℕ) (Wf Df : ℕ → ℕ) (Wb Db : ℕ) : LayerSchedule :=
  degreeDispatch (fun d => nodeArm select factor q d r c m (Wf d) (Df d)) q Wb Db
    (2 * scaledPolynomialRecordWidth q)

/-! ## The selection bits read by the node -/

/-- The first bit says whether a valid split was found. -/
theorem neffSelectionBit_found {q : ℕ} (B : NeffPanelBudget) (P : ℚ[X])
    (out : Option (GaussianFraction × RationalNeffSplit)) (h : 0 < neffSelectionWidth q) :
    neffSelectionBit (q := q) B P out ⟨0, h⟩ = out.isSome := by
  cases out with
  | none => rfl
  | some zs =>
    obtain ⟨z, s⟩ := zs
    unfold neffSelectionBit
    dsimp only
    rw [dite_eq_left rfl]
    rfl

/-- A successful selection stores the cone degree of each side in its prescribed record field. -/
theorem neffSelectionBit_cone {q : ℕ} (B : NeffPanelBudget) (P : ℚ[X]) (z : GaussianFraction)
    (s : RationalNeffSplit) (side : Bool) (b : Fin (2 ^ q))
    (h : coneOffset q side + b.val < neffSelectionWidth q) :
    neffSelectionBit (q := q) B P (some (z, s)) ⟨coneOffset q side + b.val, h⟩ =
      modularBit ((B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s side : ℕ) :
        ZMod (2 ^ (2 ^ q))) b := by
  have hb := b.isLt
  unfold neffSelectionBit
  dsimp only
  rw [dite_eq_right (show ¬ (coneOffset q side + b.val = 0) by unfold coneOffset; omega),
    dite_eq_right (show ¬ (coneOffset q side + b.val < 1 + 3 * 2 ^ q) by unfold coneOffset; omega)]
  have hk : coneOffset q side + b.val - (1 + 3 * 2 ^ q) = (side.toNat + 1) * 2 ^ q + b.val := by
    unfold coneOffset; omega
  have hmod : ((side.toNat + 1) * 2 ^ q + b.val) % 2 ^ q = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [hk]
  cases side
  · simp only [Bool.toNat_false, zero_add, one_mul]
    rw [ite_eq_right (show ¬ (2 ^ q + b.val < 2 ^ q) by omega),
      ite_eq_left (show 2 ^ q + b.val < 2 * 2 ^ q by omega)]
    congr 1
    exact Fin.ext (by simpa using hmod)
  · simp only [Bool.toNat_true]
    rw [ite_eq_right (show ¬ ((1 + 1) * 2 ^ q + b.val < 2 ^ q) by omega),
      ite_eq_right (show ¬ ((1 + 1) * 2 ^ q + b.val < 2 * 2 ^ q) by omega)]
    congr 1
    exact Fin.ext (by simpa using hmod)

end RelativizedClasses
