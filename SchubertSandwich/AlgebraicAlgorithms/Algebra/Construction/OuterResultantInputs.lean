import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.OuterResultantRoute
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.CoefficientPrefixRouting

/-! # Exact routing into the outer affine resultant coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The computed equation banks and the literal linear form give the standard
resultant determinant input. -/
theorem outerResultantInputs_pack {q n b B d countWidth : ℕ} (hB : 1 < B)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1 + (b + 2))) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin (n + 1 + (b + 2))) ℤ)
    (hu : ∀ i, u i = X (resultantVariableOrder n b (.inl i))) (read : ℕ → Bool)
    (hDegree : ∀ (i : Fin n) (s : Fin (B ^ n)),
      ((f i).coeff (exponentAtAddress B s.val)).totalDegree < B)
    (hRead : ∀ (i : Fin n) (s : Fin (B ^ n))
      (e : Fin (n + 1 + (b + 2)) →₀ ℕ), (∀ j, e j < B) → ∀ bit : Fin (2 ^ q),
      read (((i.val * B ^ n + s.val) * 2 ^ q + radixExponent B e) *
        (productSchedule q).width + bit.val) =
        modularBit (((f i).coeff (exponentAtAddress B s.val)).coeff e : Word q) bit) :
    let count := B ^ (n + 1 + (b + 2))
    (fun wire : Fin (resultantDeterminantSchedule q n B d count countWidth).literalCount =>
      (outerResultantRoute q n B count wire.val).eval read) =
    resultantDeterminantInputs B B d count countWidth f u := by
  intro count
  funext wire
  let N := 2 ^ q
  let W := N * N
  let K := B ^ n
  let P := (productSchedule q).width
  let address : Fin (((n + 1) * K) * W) := wire
  obtain ⟨block, localSlot, hw⟩ := exists_block_address address
  obtain ⟨row, spatial, hb⟩ := exists_block_address (show Fin ((n + 1) * K) from block)
  obtain ⟨parameter, bit, hp⟩ := exists_block_address (show Fin (N * N) from localSlot)
  change wire.val = block.val * W + localSlot.val at hw
  change block.val = row.val * K + spatial.val at hb
  change localSlot.val = parameter.val * N + bit.val at hp
  have hBlock : wire.val / W = block.val := by rw [hw, block_address_div block localSlot]
  have hLocal : wire.val % W = localSlot.val := by rw [hw, block_address_mod block localSlot]
  have hRow : block.val / K = row.val := by rw [hb, block_address_div row spatial]
  have hParam : localSlot.val / N = parameter.val := by rw [hp, block_address_div parameter bit]
  have hBit : localSlot.val % N = bit.val := by rw [hp, block_address_mod parameter bit]
  have hWireBit : wire.val % N = bit.val := by
    rw [hw, show block.val * W = N * (block.val * N) by
      dsimp only [W]
      ac_rfl, Nat.mul_add_mod, hBit]
  have hAddress : wire.val = (row.val * K + spatial.val) * W + localSlot.val := hw.trans
    (by rw [hb])
  have hK : 0 < K := Nat.pow_pos (Nat.zero_lt_of_lt hB)
  change
    (if wire.val / W / K < n then
      if wire.val % W / N < count then
        AddressedGate.copy (((wire.val / W) * N + wire.val % W / N) * P + wire.val % N)
      else AddressedGate.constant false
    else resultantLinearBankGate q n B B (wire.val - n * K * W)).eval read =
      resultantCoefficientBits (q := q) B B f u wire.val
  rw [hBlock, hRow, hLocal, hParam, hWireBit]
  by_cases hr : row.val < n
  · rw [ite_eq_left hr, hAddress, resultantCoefficientBits_at B B hK f u row.val
      spatial.val spatial.isLt localSlot, dite_eq_left hr]
    let i : Fin n := ⟨row.val, hr⟩
    let p := (f i).coeff (exponentAtAddress B spatial.val)
    let shifted (a : ℕ) := read ((block.val * N) * P + a)
    have hShift : ∀ (e : Fin (n + 1 + (b + 2)) →₀ ℕ), (∀ j, e j < B) →
        ∀ j : Fin N, shifted (radixExponent B e * P + j.val) =
          modularBit (p.coeff e : Word q) j := by
      intro e he j
      dsimp only [shifted, p]
      rw [← Nat.add_assoc, ← Nat.add_mul, hb]
      exact hRead i spatial e he j
    have href := coefficientPrefixRoute_eval hB p (hDegree i spatial) P shifted hShift localSlot
    change _ = polynomialPrefixBits (radixWordPolynomial B p) localSlot
    rw [← href]
    change _ =
      (if localSlot.val / N < count then
        AddressedGate.copy (localSlot.val / N * P + localSlot.val % N)
      else AddressedGate.constant false).eval shifted
    rw [hParam, hBit]
    by_cases h : parameter.val < count
    · simp only [h, ite_true, AddressedGate.eval, shifted, Nat.add_mul, Nat.add_assoc]
    · simp only [h, ite_false, AddressedGate.eval]
  · rw [ite_eq_right hr]
    have hrow : row.val = n := by have := row.isLt; omega
    let shift : Fin (K * W) :=
      ⟨spatial.val * W + localSlot.val, block_address_lt spatial localSlot⟩
    have hSum : wire.val = n * K * W + shift.val := by
      rw [hAddress, hrow, Nat.add_mul, Nat.add_assoc]
    have hSub : wire.val - n * K * W = shift.val := by
      rw [hSum, Nat.add_sub_cancel_left]
    rw [hSub]
    exact (resultantLinearBankGate_eval hB B f u hu shift read).trans
      (congrArg (resultantCoefficientBits (q := q) B B f u) hSum.symm)

/-- The routed outer resultant returns the coefficient of the symbolic resultant
at the requested parameter address. -/
theorem outerResultantSchedule_coeff {q n b B sampleBits : ℕ} {source : LayerSchedule}
    (input : Fin source.literalCount → Bool) (hq : 0 < q) (hB : 1 < B) (d : ℕ)
    (hOrder : B ^ n + 1 ≤ 2 ^ q) (hD : affineResultantDegree n d < B)
    (hc : B ^ (n + 1 + (b + 2)) + 1 ≤ 2 ^ q)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1 + (b + 2))) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin (n + 1 + (b + 2))) ℤ)
    (hu : ∀ i, u i = X (resultantVariableOrder n b (.inl i)))
    (hDegree : ∀ (i : Fin n) (s : Fin (B ^ n)),
      ((f i).coeff (exponentAtAddress B s.val)).totalDegree < B)
    (hRead : ∀ (i : Fin n) (s : Fin (B ^ n))
      (e : Fin (n + 1 + (b + 2)) →₀ ℕ), (∀ j, e j < B) → ∀ bit : Fin (2 ^ q),
      source.contents input source.depth
        (((i.val * B ^ n + s.val) * 2 ^ q + radixExponent B e) *
          (productSchedule q).width + bit.val) =
        modularBit (((f i).coeff (exponentAtAddress B s.val)).coeff e : Word q) bit)
    (hA : ∀ i j, (paddedAffineResultantMatrix B f d u i j).totalDegree < B)
    (hd : (affineResultant f d u).totalDegree < B)
    (e : Fin (n + 1 + (b + 2)) →₀ ℕ) (he : ∀ j, e j < B) (bit : Fin (2 ^ q)) :
    let count := B ^ (n + 1 + (b + 2))
    let width := integerGridDeterminantWidth count sampleBits
    let C := outerResultantSchedule source q n B d count width
    (∀ i : Fin count, |(radixMatrixSample B (paddedAffineResultantMatrix B f d u)
      (i.val : ℤ)).det| ≤ 2 ^ sampleBits) →
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    C.contents input C.depth
      (radixExponent B e * (parallelDivisionSchedule q width).width + bit.val) =
        modularBit ((affineResultant f d u).coeff e : Word q) bit := by
  intro count width C hSample hWidth
  let T := resultantDeterminantSchedule q n B d count width
  let route := outerResultantRoute q n B count
  change (source.routeInto T route).contents input (source.routeInto T route).depth _ = _
  have hInputs := outerResultantInputs_pack (q := q) (d := d) (countWidth := width) hB f u hu
    (source.contents input source.depth) hDegree hRead
  rw [LayerSchedule.routeInto_contents, hInputs]
  exact resultantDeterminantSchedule_coeff hq hB B d hOrder hD hB hc f u hA hd hSample hWidth
    e he bit

end RelativizedClasses
