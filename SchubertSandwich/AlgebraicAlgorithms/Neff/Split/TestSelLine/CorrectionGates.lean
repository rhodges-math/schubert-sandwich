import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Kit

/-! # Tests selection, line gadgets: the Sturm start correction

On a loaded pair `remainderPairBits U V` with `natDegree < 2 ^ q` and narrow coefficients, result
`t * 2 ^ q` (`t < 2`) of `corrSchedule q` is `integerVariationCorrection U V t`:
`U ≠ 0 ∧ natDegree U < natDegree V ∧ (U t ≠ 0 ∨ V t ≠ 0)`.

* `corrFlags`: nonzero flags of the `2 * 2 ^ q` coefficient words;
* `corrSuffix`: flag `k` = some coefficient `j ≥ k` of `U` is nonzero;
* `corrOnes`: `U(1) ≠ 0`, `V(1) ≠ 0` (word sums, then disjunctions);
* three gate layers and a final pair of disjunctions.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## Arithmetic facts -/

/-- A two-word location and local bit offset stay within the packed pair. -/
theorem fin2_mul_add_lt {q : ℕ} (t : Fin 2) {k : ℕ} (hk : k < 2 ^ q) : t.val * 2 ^ q + k <
    2 * 2 ^ q := by
  have : t.val * 2 ^ q ≤ 1 * 2 ^ q := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ t.isLt)
  omega

/-- A row start stays inside a positive number of coefficient planes. -/
theorem mul_two_pow_lt {q k : ℕ} (hk : k < 2 ^ q) {c : ℕ} (hc : 0 < c) :
    k * 2 ^ q < c * 2 ^ q * 2 ^ q := by
  have h1 : k * 2 ^ q < 2 ^ q * 2 ^ q := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos q)
  have h2 : 2 ^ q * 2 ^ q ≤ c * 2 ^ q * 2 ^ q := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hc
  omega

/-- Summing through a strict degree bound gives evaluation at one. -/
theorem coeff_sum_eq_eval_one {X : ℤ[X]} {n : ℕ} (h : X.natDegree < n) :
    ∑ j ∈ Finset.range n, X.coeff j = X.eval 1 := by
  rw [eval_eq_sum_range' h]
  simp

/-- Evaluation at one costs at most the word exponent in additional magnitude bits. -/
theorem abs_eval_one_le {X : ℤ[X]} {q B : ℕ} (h : X.natDegree < 2 ^ q) (hX : ∀ j, |X.coeff j|
    ≤ (2 : ℤ) ^ B) :
    |X.eval 1| ≤ (2 : ℤ) ^ (B + q) := by
  rw [← coeff_sum_eq_eval_one h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (2 ^ q), (2 : ℤ) ^ B := Finset.sum_le_sum (fun j _ => hX j)
    _ = (2 : ℤ) ^ (B + q) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add]
      push_cast
      ring

/-- The circuit form of the correction. -/
theorem correction_iff {U V : ℤ[X]} {n : ℕ} (hU : U.natDegree < n) (hV : V.natDegree < n)
    (E : Prop) :
    (∃ k : Fin n, (¬ (∃ j : Fin n, k.val ≤ j.val ∧ U.coeff j ≠ 0) ∧ V.coeff k ≠ 0) ∧
        ((∃ j : Fin n, 0 ≤ j.val ∧ U.coeff j ≠ 0) ∧ E)) ↔
      (U ≠ 0 ∧ U.natDegree < V.natDegree ∧ E) := by
  constructor
  · rintro ⟨k, ⟨hS, hVk⟩, ⟨j, -, hUj⟩, hE⟩
    have hU0 : U ≠ 0 := fun h => hUj (by simp [h])
    refine ⟨hU0, ?_, hE⟩
    have h1 : U.natDegree < k.val :=
      lt_of_not_ge fun h => hS ⟨⟨U.natDegree, hU⟩, h, leadingCoeff_ne_zero.mpr hU0⟩
    have h2 : k.val ≤ V.natDegree := le_natDegree_of_ne_zero hVk
    omega
  · rintro ⟨hU0, hlt, hE⟩
    have hV0 : V ≠ 0 := by
      rintro rfl
      simp at hlt
    refine ⟨⟨V.natDegree, hV⟩, ⟨?_, leadingCoeff_ne_zero.mpr hV0⟩,
      ⟨⟨U.natDegree, hU⟩, Nat.zero_le _, leadingCoeff_ne_zero.mpr hU0⟩, hE⟩
    rintro ⟨j, hj, hUj⟩
    exact hUj (coeff_eq_zero_of_natDegree_lt (by simp only at hj; omega))

/-! ## The schedule -/

/-- The loaded pair. -/
abbrev pairSource (q : ℕ) : LayerSchedule := bitSource (2 * (2 ^ q * 2 ^ q))

/-- Nonzero flags of the `2 * 2 ^ q` coefficient words (`U`, then `V`), flag `j` at `j * 2 ^ q`. -/
abbrev corrFlags (q : ℕ) : LayerSchedule := flagBank (pairSource q) 0 (2 ^ q) q (2 * 2 ^ q)

/-- Suffix flag `k` of `U`: some flag `j ≥ k` is set. -/
def corrSuffixRoute (q : ℕ) : ℕ → AddressedGate :=
  selBlockRoute (2 ^ q) (2 ^ q) (fun k j => if k ≤ j then .copy (j * 2 ^ q) else .constant false)

/-- Reduce each suffix of the first polynomial's flags by disjunction. -/
abbrev corrSuffix (q : ℕ) : LayerSchedule :=
  (corrFlags q).routeInto ((balancedDisjunction q).replicate (2 ^ q)) (corrSuffixRoute q)

/-- Sum of the coefficient words of `U` (block `0`) and of `V` (block `1`). -/
def corrSumRoute (q : ℕ) : ℕ → AddressedGate :=
  selBlockRoute (wordSumSchedule q).width (wordSumSchedule q).literalCount
    (fun t w => selWordSumRoute q (fun b i => .copy (t * (2 ^ q * 2 ^ q) + (b * 2 ^ q + i))) w)

/-- Sum the coefficients of each polynomial in a separate word bank. -/
abbrev corrSums (q : ℕ) : LayerSchedule :=
  (pairSource q).routeInto ((wordSumSchedule q).replicate 2) (corrSumRoute q)

/-- `U(1) ≠ 0` at `0`, `V(1) ≠ 0` at `2 ^ q`. -/
abbrev corrOnes (q : ℕ) : LayerSchedule := flagBank (corrSums q) 0 (wordSumSchedule q).width q 2

/-- Combine the suffix flags, coefficient flags and endpoint tests. -/
abbrev corrBank (q : ℕ) : LayerSchedule :=
  (corrSuffix q).parallelPair ((corrFlags q).parallelPair (corrOnes q))

/-- `¬ s_k`, `V_k ≠ 0`, `s_0`, `e_0`, `e_1`. -/
def corrGate1 (q RS RF w : ℕ) : AddressedGate :=
  if w < 2 ^ q then .neg (w * 2 ^ q)
  else if w < 2 * 2 ^ q then .copy (RS + (w - 2 ^ q + 2 ^ q) * 2 ^ q)
  else if w = 2 * 2 ^ q then .copy (0 * 2 ^ q)
  else if w = 2 * 2 ^ q + 1 then .disj (RS + 0 * 2 ^ q) (RS + (0 + 2 ^ q) * 2 ^ q)
  else .disj (RS + (RF + 0 * 2 ^ q)) (RS + (RF + 1 * 2 ^ q))

/-- `a_k = ¬ s_k ∧ V_k ≠ 0`, `g_t = s_0 ∧ e_t`. -/
def corrGate2 (q w : ℕ) : AddressedGate :=
  if w < 2 ^ q then .conj w (2 ^ q + w) else .conj (2 * 2 ^ q) (2 * 2 ^ q + 1 + (w - 2 ^ q))

/-- `a_k ∧ g_t` at `t * 2 ^ q + k`. -/
def corrGate3 (q w : ℕ) : AddressedGate := .conj (w % 2 ^ q) (2 ^ q + w / 2 ^ q)

/-- Gather the coefficient and endpoint flags into the two variation corrections. -/
abbrev corrTail (S : LayerSchedule) (q RS RF : ℕ) : LayerSchedule :=
  flagBank (gateLayer (gateLayer (gateLayer S (2 * 2 ^ q + 3) (corrGate1 q RS RF)) (2 ^ q + 2)
    (corrGate2 q)) (2 * 2 ^ q) (corrGate3 q)) 0 (2 ^ q) q 2

/-- The correction bits at `t * 2 ^ q`, `t < 2`. -/
abbrev corrSchedule (q : ℕ) : LayerSchedule :=
  corrTail (corrBank q) q (corrSuffix q).resultCount (corrFlags q).resultCount

/-! ## The gate tail -/

section Tail

variable (S : LayerSchedule) (q RS RF : ℕ) (input : Fin S.literalCount → Bool)

private abbrev G1 := gateLayer S (2 * 2 ^ q + 3) (corrGate1 q RS RF)
private abbrev G2 := gateLayer (G1 S q RS RF) (2 ^ q + 2) (corrGate2 q)
private abbrev G3 := gateLayer (G2 S q RS RF) (2 * 2 ^ q) (corrGate3 q)

private theorem g1_neg {k : ℕ} (hk : k < 2 ^ q) :
    (G1 S q RS RF).contents input (G1 S q RS RF).depth k = !S.contents input S.depth
      (k * 2 ^ q) := by
  rw [gateLayer_contents (i := k) _ _ _ _ (by omega), corrGate1, ite_eq_left hk, AddressedGate.eval]

private theorem g1_v {k : ℕ} (hk : k < 2 ^ q) :
    (G1 S q RS RF).contents input (G1 S q RS RF).depth (2 ^ q + k) =
      S.contents input S.depth (RS + (k + 2 ^ q) * 2 ^ q) := by
  rw [gateLayer_contents (i := 2 ^ q + k) _ _ _ _ (by omega), corrGate1,
    ite_eq_right (by omega), ite_eq_left (by omega), AddressedGate.eval, Nat.add_sub_cancel_left]

private theorem g1_s0 :
    (G1 S q RS RF).contents input (G1 S q RS RF).depth (2 * 2 ^ q) =
      S.contents input S.depth (0 * 2 ^ q) := by
  rw [gateLayer_contents (i := 2 * 2 ^ q) _ _ _ _ (by omega), corrGate1,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, AddressedGate.eval]

private theorem g1_e (t : Fin 2) :
    (G1 S q RS RF).contents input (G1 S q RS RF).depth (2 * 2 ^ q + 1 + t.val) =
      if t.val = 0 then
        (S.contents input S.depth (RS + 0 * 2 ^ q) || S.contents input S.depth (RS + (0 + 2
          ^ q) * 2 ^ q))
      else
        (S.contents input S.depth (RS + (RF + 0 * 2 ^ q)) ||
          S.contents input S.depth (RS + (RF + 1 * 2 ^ q))) := by
  have ht := t.isLt
  rw [gateLayer_contents (i := 2 * 2 ^ q + 1 + t.val) _ _ _ _ (by omega), corrGate1,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h : t.val = 0
  · rw [ite_eq_left (by omega), ite_eq_left h, AddressedGate.eval]
  · rw [ite_eq_right (by omega), ite_eq_right h, AddressedGate.eval]

private theorem g2_a {k : ℕ} (hk : k < 2 ^ q) :
    (G2 S q RS RF).contents input (G2 S q RS RF).depth k =
      ((!S.contents input S.depth (k * 2 ^ q)) && S.contents input S.depth (RS + (k + 2 ^ q)
        * 2 ^ q)) := by
  rw [gateLayer_contents (i := k) _ _ _ _ (by omega), corrGate2, ite_eq_left hk, AddressedGate.eval,
    g1_neg S q RS RF input hk, g1_v S q RS RF input hk]

private theorem g2_g (t : Fin 2) :
    (G2 S q RS RF).contents input (G2 S q RS RF).depth (2 ^ q + t.val) =
      (S.contents input S.depth (0 * 2 ^ q) &&
        if t.val = 0 then
          (S.contents input S.depth (RS + 0 * 2 ^ q) || S.contents input S.depth (RS + (0 +
            2 ^ q) * 2 ^ q))
        else
          (S.contents input S.depth (RS + (RF + 0 * 2 ^ q)) ||
            S.contents input S.depth (RS + (RF + 1 * 2 ^ q)))) := by
  have ht := t.isLt
  rw [gateLayer_contents (i := 2 ^ q + t.val) _ _ _ _ (by omega), corrGate2, ite_eq_right
    (by omega),
    AddressedGate.eval, Nat.add_sub_cancel_left, g1_s0, g1_e]

/-- An endpoint correction is set exactly when a coefficient index passes its suffix and endpoint
tests. -/
theorem corrTail_contents (t : Fin 2) :
    (corrTail S q RS RF).contents input (corrTail S q RS RF).depth (t.val * 2 ^ q) =
      decide (∃ k : Fin (2 ^ q),
        (((!S.contents input S.depth (k.val * 2 ^ q)) &&
            S.contents input S.depth (RS + (k.val + 2 ^ q) * 2 ^ q)) &&
          (S.contents input S.depth (0 * 2 ^ q) &&
            if t.val = 0 then
              (S.contents input S.depth (RS + 0 * 2 ^ q) ||
                S.contents input S.depth (RS + (0 + 2 ^ q) * 2 ^ q))
            else
              (S.contents input S.depth (RS + (RF + 0 * 2 ^ q)) ||
                S.contents input S.depth (RS + (RF + 1 * 2 ^ q))))) = true) := by
  rw [flagBank_contents]
  have key : ∀ k : Fin (2 ^ q), (G3 S q RS RF).contents input (G3 S q RS RF).depth
      (0 + (t.val * 2 ^ q + k.val)) =
      (((!S.contents input S.depth (k.val * 2 ^ q)) &&
            S.contents input S.depth (RS + (k.val + 2 ^ q) * 2 ^ q)) &&
          (S.contents input S.depth (0 * 2 ^ q) &&
            if t.val = 0 then
              (S.contents input S.depth (RS + 0 * 2 ^ q) ||
                S.contents input S.depth (RS + (0 + 2 ^ q) * 2 ^ q))
            else
              (S.contents input S.depth (RS + (RF + 0 * 2 ^ q)) ||
                S.contents input S.depth (RS + (RF + 1 * 2 ^ q))))) := by
    intro k
    have hm : (t.val * 2 ^ q + k.val) % 2 ^ q = k.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    have hd : (t.val * 2 ^ q + k.val) / 2 ^ q = t.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt k.isLt,
        Nat.zero_add]
    rw [Nat.zero_add, gateLayer_contents (i := t.val * 2 ^ q + k.val) _ _ _ _
      (fin2_mul_add_lt t k.isLt), corrGate3, AddressedGate.eval, hm, hd,
      g2_a S q RS RF input k.isLt, g2_g]
  simp only [key]

end Tail

end RelativizedClasses
