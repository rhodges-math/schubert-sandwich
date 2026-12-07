import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.MathC

/-! # Tests selection, pass block: the evaluation contract -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

namespace PassData

/-- At positive degree the band denominator is exactly twice the degree squared plus the degree. -/
theorem passD_le (d : ℕ) (hd : 1 ≤ d) : passD d = 2 * d ^ 2 + d := by
  have e : d * (2 * d + 1) = 2 * d ^ 2 + d := by ring
  have h1 : 1 ≤ d * (2 * d + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold passD
  omega

/-- The bit budget makes every register word wide enough. -/
theorem wide_of_bits {lbits : ℕ → ℕ → ℕ → ℕ} (D : PassData) {w : ℕ} (hd : 2 ≤ D.d)
    (hb : D.band < 2 * D.d + 1) (hq : passBits lbits D.d D.r D.c w < 2 ^ D.q) : D.Wide := by
  have hB : passSamples D.d D.r D.c + 4 * D.d + D.r + D.c + 16 ≤ passBits lbits D.d D.r D.c w := by
    unfold passBits; omega
  have hqq : 2 ^ D.q < 2 ^ (2 ^ D.q) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_two_pow_self)
  have hsmall := small_le_pow D.d
  have hpow : 2 ^ (4 * D.d + 4) ≤ 2 ^ (2 ^ D.q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD := passD_le D.d (by omega)
  have hK : passK D.d ≤ D.d := by unfold passK; omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega,
    by omega⟩

/-- Mapping a rational polynomial to Gaussian coefficients preserves its degree. -/
theorem natDegree_of_val {node : GaussianScaledPolynomial} {P : ℚ[X]}
    (hval : node.value = P.map (algebraMap ℚ GaussianRational)) :
    node.value.natDegree = P.natDegree := by
  rw [hval]
  exact natDegree_map_eq_of_injective (algebraMap ℚ GaussianRational).injective P

variable (D : PassData)

/-- At either interior slope the guarded word equals the corresponding Neff cone degree. -/
theorem cnt_cone (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) {P : ℚ[X]}
    (hval : D.node.value = P.map (algebraMap ℚ GaussianRational)) (mb : ℕ) {τ : ℕ} (hτ : 4 ≤ τ)
    (hτ6 : τ < 6) :
    D.cnt τ = (⟨D.d, D.c, D.r, mb⟩ : NeffPanelBudget).coneDegree
      (P.map (algebraMap ℚ GaussianRational)) D.split (side τ) := by
  rw [D.cnt_eq hW hdeg hτ6, hval]
  have e : τ / 2 = 2 := by omega
  rw [e]
  rfl

/-- Modulo one block width subtracts that width from an offset in the second block. -/
theorem mod_sub {k N : ℕ} (h1 : N ≤ k) (h2 : k < 2 * N) : k % N = k - N := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- Modulo one block width subtracts twice that width from an offset in the third block. -/
theorem mod_sub2 {k N : ℕ} (h1 : 2 * N ≤ k) (h2 : k < 3 * N) : k % N = k - 2 * N := by
  rw [Nat.mod_eq_sub_mod (by omega : N ≤ k), Nat.mod_eq_sub_mod (by omega : N ≤ k - N),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The output bits are the contract's bits. -/
theorem outBit_spec (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d)
    (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) {P : ℚ[X]} (hP : P.natDegree = D.d)
    (hval : D.node.value = P.map (algebraMap ℚ GaussianRational)) (mb : ℕ)
    (j : Fin (neffSelectionWidth D.q)) :
    D.outBit j.val = if j.val = 0 then
        rationalNeffSplitPass P (2 ^ D.r) ((1 / 2 : ℚ) ^ D.c) D.R D.split
      else neffSelectionBit (⟨D.d, D.c, D.r, mb⟩ : NeffPanelBudget) P
        (some (centerFraction D.c D.m, D.split)) j := by
  unfold outBit
  by_cases h0 : j.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact D.rational_pass hW hdeg hm hP hval
  rw [ite_eq_right h0, ite_eq_right h0]
  unfold neffSelectionBit
  dsimp only
  rw [dite_eq_right h0]
  have hj := j.isLt
  unfold neffSelectionWidth at hj
  by_cases h1 : j.val < 1 + 3 * 2 ^ D.q
  · rw [ite_eq_left h1, dite_eq_left h1]
    exact passRB_record _ (by omega)
  rw [ite_eq_right h1, dite_eq_right h1]
  unfold modularBit
  dsimp only
  by_cases h2 : j.val - (1 + 3 * 2 ^ D.q) < 2 ^ D.q
  · rw [ite_eq_left h2, ite_eq_left h2, Nat.mod_eq_of_lt h2]
    rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : j.val - (1 + 3 * 2 ^ D.q) < 2 * 2 ^ D.q
  · rw [ite_eq_left h3, ite_eq_left h3, mod_sub (by omega) h3,
      D.cnt_cone hW hdeg hval mb (τ := 4) (by norm_num) (by norm_num)]
    rfl
  rw [ite_eq_right h3, ite_eq_right h3, mod_sub2 (by omega) (by omega),
    D.cnt_cone hW hdeg hval mb (τ := 5) (by norm_num) (by norm_num)]
  rfl

/-- The evaluation contract for one pass-data record. -/
theorem eval_data {avoid variation : ℕ → ℕ → LayerSchedule} {lbits : ℕ → ℕ → ℕ → ℕ}
    (hL : LineGadgets avoid variation lbits) {w : ℕ} (hd : 2 ≤ D.d)
    {P : ℚ[X]} (hP : P.natDegree = D.d) (hval : D.node.value = P.map (algebraMap ℚ
      GaussianRational))
    (hn : D.node.numerator.natDegree ≤ D.d) (hfit : D.node.FitsPrefix (D.d + 1) w)
    (hq : passBits lbits D.d D.r D.c w < 2 ^ D.q) (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4))
    (hb : D.band < 2 * D.d + 1) (mb : ℕ)
    (hlit : (passBlock avoid variation D.q D.d D.r D.c).literalCount =
      scaledPolynomialRecordWidth D.q + 2 * 2 ^ D.q)
    (j : Fin (neffSelectionWidth D.q)) :
    (passBlock avoid variation D.q D.d D.r D.c).contents
        (fun i => passInputs D.node D.m D.band (Fin.cast hlit i))
        (passBlock avoid variation D.q D.d D.r D.c).depth j.val =
      if j.val = 0 then
        rationalNeffSplitPass P (2 ^ D.r) ((1 / 2 : ℚ) ^ D.c) D.R D.split
      else neffSelectionBit (⟨D.d, D.c, D.r, mb⟩ : NeffPanelBudget) P
        (some (centerFraction D.c D.m, D.split)) j := by
  have hW := D.wide_of_bits hd hb hq
  have hdeg : D.node.value.natDegree = D.d := (natDegree_of_val hval).trans hP
  have hl : lbits D.d w (passEndBits D.d D.r D.c) < 2 ^ D.q := by
    have : lbits D.d w (passEndBits D.d D.r D.c) ≤ passBits lbits D.d D.r D.c w := by
      unfold passBits; omega
    omega
  have hA : ∀ i < 9, (avoid D.q D.d).contents
      (fun k => lineTestInputs D.node (D.point (passAvoidA i)) (D.point (passAvoidB i))
        (Fin.cast (hL.avoid_literal D.q D.d) k)) (avoid D.q D.d).depth 0 = D.avoidVal i :=
    fun i _ => hL.avoid_eval hl D.node _ _ hn hfit (D.point_fits hm hb _) (D.point_fits hm hb _)
  have hV : ∀ β < 18, ∀ t < 2, ∀ b < 2 ^ D.q, (variation D.q D.d).contents
      (fun k => lineTestInputs D.node (D.point (passEdgeA β)) (D.point (passEdgeB β))
        (Fin.cast (hL.variation_literal D.q D.d) k)) (variation D.q D.d).depth
        (t * 2 ^ D.q + b) = passWB (D.vw β t) b :=
    fun β _ t ht b hb' => hL.variation_eval hl D.node _ _ hn hfit (D.point_fits hm hb _)
      (D.point_fits hm hb _) ⟨t, ht⟩ ⟨b, hb'⟩
  have h12 := D.holds_S12 (D.holds_S9 hW.fits (hL.avoid_literal _ _) (hL.avoid_result _ _) hA
    (hL.variation_literal _ _) (hL.variation_result _ _) hV)
  have hin : (fun i => passInputs D.node D.m D.band (Fin.cast hlit i)) =
      (fun i => D.ideal i.val) := funext fun i => D.passInputs_eq _
  rw [hin, D.passBlock_ideal hW.fits h12 j.isLt]
  exact D.outBit_spec hW hdeg hm hP hval mb j

end PassData

end RelativizedClasses
