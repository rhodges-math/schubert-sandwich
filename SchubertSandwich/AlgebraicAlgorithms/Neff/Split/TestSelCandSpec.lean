import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandValBounds2

/-! # Candidate bank: the slot program meets the step specifications -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

/-! ## Spec constructors -/

section Specs

variable {q : ℕ} {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} {rec : GaussianScaledPolynomial}
  {val : ℕ → ℤ} {k : ℕ}

/-- A register already present in the file is a valid operand source. -/
theorem ok_reg {i : ℕ} (h : i < k) : (Src.reg i).ok q k := h

/-- A binary instruction meets its specification when both operands are valid and the result is
correct. -/
theorem spec_bin (o : BinOp) {s1 s2 : Src} (h1 : s1.ok q k) (h2 : s2.ok q k)
    (hv : val k = o.apply (s1.value A D val) (s2.value A D val)) :
    (Instr.bin o s1 s2).Spec q base A D rec val k := by
  unfold Instr.Spec
  exact ⟨h1, h2, hv⟩

/-- A fitting flag and valid operands give the conditional instruction its semantic
specification. -/
theorem spec_mux {f : Flag} {s1 s2 : Src} (hk : f.reg < k) (hf : f.Fits q val) (h1 : s1.ok q k)
    (h2 : s2.ok q k) (hv : val k = if f.sem val then s1.value A D val else s2.value A D val) :
    (Instr.mux f s1 s2).Spec q base A D rec val k := by
  unfold Instr.Spec
  exact ⟨hk, hf, h1, h2, hv⟩

/-- A fitting source word and its zero test give the nonzero instruction its specification. -/
theorem spec_nz {s : Src} (hs : s.ok q k) (hf : signedWordFits (2 ^ q) (s.value A D val))
    (hv : val k = if s.value A D val ≠ 0 then 1 else 0) :
    (Instr.nz s).Spec q base A D rec val k := by
  unfold Instr.Spec
  exact ⟨hs, hf, hv⟩

/-- A valid source and fitting polynomial give the dyadic evaluation instruction its
specification. -/
theorem spec_eval {d c : ℕ} {s : Src} (hs : s.ok q k) (hq : 2 ≤ q) (hd : d < taylorBankHalf q)
    (hdeg : rec.numerator.natDegree ≤ d) (hv : val k = evalNumer rec d c (s.value A D val)) :
    (Instr.eval d c s).Spec q base A D rec val k := by
  unfold Instr.Spec
  exact ⟨hs, hq, hd, hdeg, hv⟩

/-- The floor instruction meets its specification on a positive fitting denominator and scaled
numerator. -/
theorem spec_floor {w p : ℕ} {s1 s2 : Src} {n e : ℤ} (h1 : s1.ok q k) (h2 : s2.ok q k)
    (hn : s1.value A D val = n) (he : s2.value A D val = e)
    (hw : fixedScaleDivisionCapacity (w + 1) w < 2 ^ q) (he0 : 0 < e) (he1 : e ≤ 2 ^ w)
    (hn1 : |n| ≤ 2 ^ (w - p)) (hp : p ≤ w) (hv : val k = ⌊(2 : ℚ) ^ p * ((n : ℚ) / (e : ℚ))⌋) :
    (Instr.floor w p s1 s2).Spec q base A D rec val k := by
  subst hn he
  unfold Instr.Spec
  exact ⟨h1, h2, hw, he0, he1, hn1, hp, hv⟩

end Specs

/-! ## The program spec -/

/-- The candidate program realizes the prescribed arithmetic register values on a valid polynomial
record. -/
theorem candProg_spec {rec : GaussianScaledPolynomial} {P : ℚ[X]} {q d r c w : ℕ} (s : ℕ)
    (base : ℕ → Bool) (hd : 2 ≤ d) (hPd : P.natDegree = d)
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (hdeg : rec.numerator.natDegree ≤ d)
    (hfit : rec.FitsPrefix (d + 1) w) (hq : candBits d r c w < 2 ^ q) :
    ProgSpec q base (fun k => (rec.numerator.coeff k).re) (rec.denominator : ℤ) rec
      (candVal rec q d r c s) (candProg q d r c s) 0 := by
  obtain ⟨h7, htb, hsize, -, -⟩ := candBits_basic hq
  obtain ⟨hcap1, hcap2⟩ := candFloorWidth_spec hq
  have h2q : 2 ≤ q := by omega
  unfold candProg candInstrs
  simp only [List.map_cons, List.map_nil, ProgSpec, Instr.size, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 0: root
  · obtain ⟨hU, hV⟩ := cU_natDegree (s := s) (q := q) (r := r) (c := c) hd hPd hP hdeg
    unfold Instr.Spec
    exact ⟨h2q, htb, hdeg, hsize, slotJ_succ_le s (by omega), hU, hV,
      fits_det (s := s) (r := r) (c := c) hdeg hfit hq, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- 6: both flags
  · exact gateBoth_spec rec q d r c s base
  -- 7 .. 17
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) trivial rfl
  · exact spec_bin _ (ok_reg (by norm_num)) trivial rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (slotSigma_ok _ _ _) (by rw [slotSigma_value]; rfl)
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) trivial rfl
  -- 18, 19
  · exact spec_mux (show 6 < 18 by norm_num) (cv6_01 rec q d r c s) (ok_reg (by norm_num)) trivial
      (by rw [ite_flag_bit0]; rfl)
  · exact spec_mux (show 6 < 19 by norm_num) (cv6_01 rec q d r c s) (ok_reg (by norm_num)) trivial
      (by rw [ite_flag_bit0]; rfl)
  -- 20, 21
  · exact spec_bin _ trivial (show d - 1 < 2 ^ q by omega) rfl
  · exact spec_bin _ trivial trivial rfl
  -- 22: floor
  · obtain ⟨hden, hden2, hnum, hc⟩ := floor_spec (s := s) hd hPd hP hdeg hfit hq
    exact spec_floor (slotNum_ok s (by norm_num)) (slotDen_ok s (by norm_num)) (slotNum_value
      _ _ _ _ _ _ _ _)
      (slotDen_value _ _ _ _ _ _ _ _) hcap2 hden hden2 hnum hc rfl
  -- 23 .. 26
  · exact spec_bin _ (ok_reg (by norm_num)) trivial rfl
  · exact spec_mux (show 23 < 24 by norm_num) (fits_cv23 (s := s) hd hPd hP hdeg hfit hq) trivial
      (ok_reg (by norm_num)) (by rw [ite_flag_top]; rfl)
  · exact spec_bin _ trivial (ok_reg (by norm_num)) rfl
  · exact spec_mux (show 25 < 26 by norm_num) (fits_cv25 (s := s) hd hPd hP hdeg hfit hq) trivial
      (ok_reg (by norm_num)) (by rw [ite_flag_top]; rfl)
  -- 27 .. 31
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (slotOff_ok _ _ _) (by rw [slotOff_value]; rfl)
  · exact spec_bin _ (ok_reg (by norm_num)) trivial rfl
  · exact spec_bin _ (ok_reg (by norm_num)) trivial rfl
  · exact spec_bin _ (ok_reg (by norm_num)) trivial rfl
  -- 32 .. 34: evaluations
  · exact spec_eval (ok_reg (by norm_num)) h2q htb hdeg rfl
  · exact spec_eval (ok_reg (by norm_num)) h2q htb hdeg rfl
  · exact spec_eval (ok_reg (by norm_num)) h2q htb hdeg rfl
  -- 35, 36
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  · exact spec_bin _ (ok_reg (by norm_num)) (ok_reg (by norm_num)) rfl
  -- 37 .. 39: zero tests
  · exact spec_nz (ok_reg (by norm_num)) (fits_cv32 (s := s) hdeg hfit hq) rfl
  · exact spec_nz (ok_reg (by norm_num)) (fits_cv35 (s := s) hdeg hfit hq) rfl
  · exact spec_nz (ok_reg (by norm_num)) (fits_cv36 (s := s) hdeg hfit hq) rfl
  -- 40 .. 44: the move
  · exact spec_mux (show 36 < 40 by norm_num) (fits_cv36 (s := s) hdeg hfit hq) (ok_reg
      (by norm_num))
      (ok_reg (by norm_num)) (by rw [ite_flag_top]; rfl)
  · exact spec_mux (show 39 < 41 by norm_num) (cv39_01 rec q d r c s) (ok_reg (by norm_num))
      (ok_reg (by norm_num)) (by rw [ite_flag_bit0]; rfl)
  · exact spec_mux (show 35 < 42 by norm_num) (fits_cv35 (s := s) hdeg hfit hq) (ok_reg
      (by norm_num))
      (ok_reg (by norm_num)) (by rw [ite_flag_top]; rfl)
  · exact spec_mux (show 38 < 43 by norm_num) (cv38_01 rec q d r c s) (ok_reg (by norm_num))
      (ok_reg (by norm_num)) (by rw [ite_flag_bit0]; rfl)
  · exact spec_mux (show 37 < 44 by norm_num) (cv37_01 rec q d r c s) (ok_reg (by norm_num))
      (ok_reg (by norm_num)) (by rw [ite_flag_bit0]; rfl)
  -- 45, 46: gates
  · exact gateValid_spec rec q d r c s base
  · exact gateOut_spec rec q d r c s base

end RelativizedClasses
