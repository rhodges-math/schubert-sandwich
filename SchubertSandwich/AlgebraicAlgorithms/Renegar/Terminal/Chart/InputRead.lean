import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.Input

/-! # Exact packed derivatives and retained registers at the free chart -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read each derivative coefficient prefix and the unchanged source registers. -/
theorem qeFreeChartInputSchedule_reads {source : LayerSchedule} {q m D : ℕ}
    (base : ℕ → AddressedGate) (input : Fin source.literalCount → Bool) (p : Fin m → Polynomial ℤ)
    (hBase : ∀ (i : Fin m) (j : Fin (Wd q)),
      (base (i.val * Wd q + j.val)).eval (source.contents input source.depth) =
        polynomialPrefixBits ((p i).map (Int.castRingHom (Word q))) j)
    (hDegree : D + 1 ≤ 2 ^ q) (hp : ∀ i, (p i).natDegree ≤ D) :
    let T := qeFreeChartInputSchedule source q m D base
    (∀ (i : Fin (m * (D + 1))) (j : Fin (Wd q)),
      T.contents input T.depth (i.val * Wd q + j.val) =
        polynomialPrefixBits ((indexedDerivativeTest p D i).map (Int.castRingHom (Word q))) j) ∧
    ∀ k : Fin source.width, T.contents input T.depth (m * (D + 1) * Wd q + k.val) =
      source.contents input source.depth k.val := by
  intro T
  let tests := m * (D + 1)
  let F := qeFreeDerivativeBank source q m D source.width base AddressedGate.copy
  let U := bitSource (tests * Wd q + source.width)
  let stride := (parallelDerivativeSchedule q 0).width
  obtain ⟨hTests, hKeep⟩ := qeFreeDerivativeBank_contents (retain := AddressedGate.copy) input p
    (fun j : Fin source.width => source.contents input source.depth j.val) hBase (fun _ =>
      rfl) hDegree hp
  have hRoute (i : Fin (tests * Wd q + source.width)) :
      T.contents input T.depth i.val =
        (qeFreeChartGather q tests i.val).eval (F.contents input F.depth) := by
    have h := congrFun (LayerSchedule.routeInto_contents F U (qeFreeChartGather q tests)
      input) i.val
    change T.contents input T.depth i.val = _ at h
    exact h.trans (bitSource_contents _ i)
  constructor
  · intro i j
    let addr : Fin (tests * Wd q + source.width) :=
      ⟨i.val * Wd q + j.val, (block_address_lt i j).trans_le (Nat.le_add_right _ _)⟩
    have h := hRoute addr
    change T.contents input T.depth (i.val * Wd q + j.val) = _ at h
    rw [h]
    change (qeFreeChartGather q tests (i.val * Wd q + j.val)).eval _ = _
    rw [qeFreeChartGather, ite_eq_left (block_address_lt i j), block_address_div i j,
      block_address_mod i j, AddressedGate.eval]
    obtain ⟨slot, bit, hj⟩ := exists_block_address j
    have h' : j = polynomialPrefixAddress slot bit := Fin.ext hj
    rw [h', polynomialPrefixBits_at, Polynomial.coeff_map, Int.coe_castRingHom]
    exact hTests i slot bit
  · intro k
    let addr : Fin (tests * Wd q + source.width) := ⟨_, Nat.add_lt_add_left k.isLt _⟩
    have h := hRoute addr
    change T.contents input T.depth (tests * Wd q + k.val) = _ at h
    rw [h]
    change (qeFreeChartGather q tests (tests * Wd q + k.val)).eval _ = _
    rw [qeFreeChartGather, ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, AddressedGate.eval]
    change F.contents input F.depth ((qeFreeDerivativeFamily q m D).width + k.val) = _
    exact hKeep k

end RelativizedClasses
