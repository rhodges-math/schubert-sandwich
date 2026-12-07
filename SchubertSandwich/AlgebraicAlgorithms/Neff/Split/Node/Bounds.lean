import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Directory
import SchubertSandwich.Encodings.UnaryBounds

/-! # Uniform bounds over exponentially many arms, shape fields, and the word exponent

* `layer_power_bound`: a uniform family with unary depth has width `≤ 2 ^ (C (|y|+1)^k)` and depth
  `≤ C (|y|+1)^k`. Applied to a family over `pair x (index bits)` this bounds every arm with index
  below `2 ^ q` by a function of `x` alone.
* `shapeD … shapeI`: the five binary fields of `NeffRealSplitShape.encode`.
* `nodeExponent K σ`: a word exponent dominating all polynomial budgets of the node. -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A uniform connection directory and unary depth give exponential width and polynomial depth
bounds. -/
theorem layer_power_bound {G : List Bool → LayerSchedule} (hG : LayerDirectory G)
    (hd : UnaryFn (fun y => (G y).depth)) :
    ∃ C k : ℕ, ∀ y, (G y).width ≤ 2 ^ (C * (y.length + 1) ^ k) ∧
      (G y).depth ≤ C * (y.length + 1) ^ k := by
  obtain ⟨C, k, h⟩ := Encodings.unaryFn_power_bound (hG.width.size_unary.add hd)
  refine ⟨C, k, fun y => ⟨?_, ?_⟩⟩
  · exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) (by have := h y; omega))
  · have := h y
    omega

/-- Pairing a word with a binary integer doubles the first length and adds the second length and
delimiter. -/
theorem pair_bits_length (x : List Bool) (n : ℕ) :
    (pair x n.bits).length = 2 * x.length + 2 + n.size := by
  rw [pair_length, Nat.size_eq_bits_len]

/-- A number below a power of two fits in as many bits as its exponent. -/
theorem size_le_of_lt_two_pow {n q : ℕ} (h : n < 2 ^ q) : n.size ≤ q := Nat.size_le.mpr h

/-! ## Shape fields -/

/-- Decode the initial degree of the split tree. -/
def shapeD (x : List Bool) : ℕ := Nat.fromBitsLE (pairFst x)
/-- Decode the radius exponent from the split shape. -/
def shapeR (x : List Bool) : ℕ := Nat.fromBitsLE (pairFst (pairSnd x))
/-- Decode the clearance exponent from the split shape. -/
def shapeC (x : List Bool) : ℕ := Nat.fromBitsLE (pairFst (pairSnd (pairSnd x)))
/-- Decode the matching precision exponent from the split shape. -/
def shapeM (x : List Bool) : ℕ := Nat.fromBitsLE (pairFst (pairSnd (pairSnd (pairSnd x))))
/-- Decode the input magnitude width from the split shape. -/
def shapeI (x : List Bool) : ℕ := Nat.fromBitsLE (pairSnd (pairSnd (pairSnd (pairSnd x))))

/-- Decoding a split shape recovers its four budget fields and input magnitude width. -/
theorem shapeFields_encode (s : NeffRealSplitShape) :
    shapeD s.encode = s.budget.initialDegree ∧ shapeR s.encode = s.budget.radiusBits ∧
      shapeC s.encode = s.budget.clearanceBits ∧ shapeM s.encode = s.budget.matchingBits ∧
      shapeI s.encode = s.inputBits := by
  simp only [shapeD, shapeR, shapeC, shapeM, shapeI, NeffRealSplitShape.encode, pairFst_pair,
    pairSnd_pair, Nat.fromBitsLE_bits, and_self]

/-- Two successive second-part reads take polynomial time. -/
theorem snd2_mem_FP : (fun x => pairSnd (pairSnd x)) ∈ FP := mem_FP_comp pairSnd_mem_FP
    pairSnd_mem_FP
/-- Three successive second-part reads take polynomial time. -/
theorem snd3_mem_FP : (fun x => pairSnd (pairSnd (pairSnd x))) ∈ FP :=
  mem_FP_comp snd2_mem_FP pairSnd_mem_FP
/-- Four successive second-part reads take polynomial time. -/
theorem snd4_mem_FP : (fun x => pairSnd (pairSnd (pairSnd (pairSnd x)))) ∈ FP :=
  mem_FP_comp snd3_mem_FP pairSnd_mem_FP

/-- The initial degree is accessible as a binary shape field. -/
theorem shapeD_directory : DirectoryNat shapeD := DirectoryNat.read pairFst_mem_FP
/-- The radius exponent is accessible as a binary shape field. -/
theorem shapeR_directory : DirectoryNat shapeR :=
  DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
/-- The clearance exponent is accessible as a binary shape field. -/
theorem shapeC_directory : DirectoryNat shapeC :=
  DirectoryNat.read (mem_FP_comp snd2_mem_FP pairFst_mem_FP)
/-- The matching precision exponent is accessible as a binary shape field. -/
theorem shapeM_directory : DirectoryNat shapeM :=
  DirectoryNat.read (mem_FP_comp snd3_mem_FP pairFst_mem_FP)
/-- The input width is accessible as a binary shape field. -/
theorem shapeI_directory : DirectoryNat shapeI := DirectoryNat.read snd4_mem_FP

/-- Total bit size of the five fields. -/
def shapeSize (x : List Bool) : ℕ :=
  (shapeD x).size + (shapeR x).size + (shapeC x).size + (shapeM x).size + (shapeI x).size

/-- The decoded shape size is polynomial-time computable in unary. -/
theorem shapeSize_unary : UnaryFn shapeSize :=
  (((shapeD_directory.size_unary.add shapeR_directory.size_unary).add
    shapeC_directory.size_unary).add
    shapeM_directory.size_unary).add shapeI_directory.size_unary

/-! ## The word exponent -/

/-- The polynomial exponent used to size all node registers. -/
def nodeExponent (K σ : ℕ) : ℕ := K + K * (K + K * (σ + 3) + 3) + 1

/-- The node sizing exponent is computable in unary from the shape size. -/
theorem nodeExponent_unary {K : ℕ} {σ : List Bool → ℕ} (h : UnaryFn σ) :
    UnaryFn (fun x => nodeExponent K (σ x)) :=
  ((UnaryFn.const K).add ((UnaryFn.const K).mul ((UnaryFn.const K).add
    ((UnaryFn.const K).mul (h.add (UnaryFn.const 3)))|>.add (UnaryFn.const 3)))).add
      (UnaryFn.const 1)

/-- Raising a bounded scale to a bounded exponent gives the stated power-of-two estimate. -/
theorem mul_pow_le_two_pow {C p X e K : ℕ} (hX : X ≤ 2 ^ e) (hC : C ≤ K) (hp : p ≤ K) :
    C * X ^ p ≤ 2 ^ (K + K * e) := by
  calc C * X ^ p ≤ 2 ^ C * (2 ^ e) ^ p :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hX p)
    _ = 2 ^ (C + e * p) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (K + K * e) := Nat.pow_le_pow_right (by norm_num)
        (Nat.add_le_add hC (by rw [Nat.mul_comm K e]; exact Nat.mul_le_mul_left e hp))

/-- **Word exponent bounds.** With `T = D + r + c + m + ib + 2`, `bound = ib + 1 + CF T^pF`,
`w = bound + CT T^pT` and all fields below `2 ^ σ`, the exponent `nodeExponent K σ` exceeds the
degree, the record budget and every polynomial budget evaluated below `T + w`. -/
theorem nodeExponent_bounds {K CT pT CF pF D r c m ib σ : ℕ}
    (hK : CT + CF + pT + pF + 1 ≤ K) (hD : D < 2 ^ σ) (hr : r < 2 ^ σ) (hc : c < 2 ^ σ)
    (hm : m < 2 ^ σ) (hi : ib < 2 ^ σ) :
    D < 2 ^ nodeExponent K σ ∧
      ib + 1 + CF * (D + r + c + m + ib + 2) ^ pF < 2 ^ nodeExponent K σ ∧
      ∀ X, X ≤ (D + r + c + m + ib + 2) + (ib + 1 + CF * (D + r + c + m + ib + 2) ^ pF +
          CT * (D + r + c + m + ib + 2) ^ pT) →
        CT * X ^ pT < 2 ^ nodeExponent K σ ∧ CF * X ^ pF < 2 ^ nodeExponent K σ := by
  set T := D + r + c + m + ib + 2 with hT
  set e1 := K + K * (σ + 3) with he1
  have hTa : T ≤ 2 ^ (σ + 3) := by
    have h8 : 2 ^ (σ + 3) = 2 ^ σ * 8 := by rw [pow_add]; norm_num
    rw [h8]
    omega
  have ha : σ + 3 ≤ e1 := by
    have : σ + 3 ≤ K * (σ + 3) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hT1 : T ≤ 2 ^ e1 := hTa.trans (Nat.pow_le_pow_right (by norm_num) ha)
  have hF1 : CF * T ^ pF ≤ 2 ^ e1 := mul_pow_le_two_pow hTa (by omega) (by omega)
  have hC1 : CT * T ^ pT ≤ 2 ^ e1 := mul_pow_le_two_pow hTa (by omega) (by omega)
  have hTw : T + (ib + 1 + CF * T ^ pF + CT * T ^ pT) ≤ 2 ^ (e1 + 2) := by
    have h4 : 2 ^ (e1 + 2) = 2 ^ e1 * 4 := by rw [pow_add]; norm_num
    rw [h4]
    omega
  have hq : K + K * (e1 + 2) < nodeExponent K σ := by
    unfold nodeExponent
    rw [← he1]
    have : K * (e1 + 2) ≤ K * (e1 + 3) := Nat.mul_le_mul_left K (by omega)
    omega
  have hlt : ∀ y, y ≤ 2 ^ (K + K * (e1 + 2)) → y < 2 ^ nodeExponent K σ := fun y hy =>
    hy.trans_lt (Nat.pow_lt_pow_right (by norm_num) hq)
  have he2 : e1 + 2 ≤ K + K * (e1 + 2) := by
    have : e1 + 2 ≤ K * (e1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmono : 2 ^ (e1 + 2) ≤ 2 ^ (K + K * (e1 + 2)) := Nat.pow_le_pow_right (by norm_num) he2
  refine ⟨hlt _ ?_, hlt _ ?_, fun X hX => ⟨hlt _ ?_, hlt _ ?_⟩⟩
  · refine le_trans ?_ hmono
    omega
  · refine le_trans ?_ hmono
    omega
  · exact mul_pow_le_two_pow (hX.trans hTw) (by omega) (by omega)
  · exact mul_pow_le_two_pow (hX.trans hTw) (by omega) (by omega)

end RelativizedClasses
