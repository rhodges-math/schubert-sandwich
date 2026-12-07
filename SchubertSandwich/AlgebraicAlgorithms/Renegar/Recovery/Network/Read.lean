import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Packing
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Exact
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Chart.Model

/-! # The physical network enumerates exactly the realized chart signs -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- Transporting the sign and exponent coordinate counts along an equality preserves the child
packet's readback. -/
theorem RecoveryChildPacked.reindexFin {n k l cap start : ℕ} {read : ℕ → Bool}
    {p : Fin n → Fin k → SignType} {e : Fin n → Fin k → Fin 3}
    (h : RecoveryChildPacked read start cap p e) (he : l = k) :
    RecoveryChildPacked read start cap (fun r => p r ∘ finCongr he) (fun r => e r ∘ finCongr
      he) := by
  subst l
  exact h

/-- Every level uses the same exact chart moments and the preceding packed sign tables. -/
theorem recoverySignNetwork_packed {R : Type*} [CommRing R]
    {q slots aux t c m D wordStart levels bound : ℕ}
    (f : R →+* ℝ) (p : Polynomial R) (tests : Fin m → Polynomial R)
    (hWordWidth : wordStart + 2 ^ t * 2 ^ q ≤ aux)
    (hQueryCount : sparseSturmQueryCount m D ≤ 2 ^ t) (hExp : 2 * m ≤ 2 ^ c)
    (hSlots : D ≤ slots) (hPos : 0 < slots) (hSquare : slots * slots + 1 ≤ 2 ^ q)
    (hBits : (slots * slots + bound) * (slots * slots) + 1 < 2 ^ q)
    (hGram : (slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1 < 2 ^ q)
    (hBound : D ≤ 2 ^ bound) :
    let sample := (p.map f).roots.toFinset
    let signs := fun x : sample => fun j => SignType.sign (((tests j).map f).eval x.val)
    let frame := fun k => (recoveryPairLayout q k slots aux).childWidth
    let pair := recoveryNetworkPair q slots aux t c m D wordStart
    ∀ (hSample : sample.card ≤ D)
      (seed : Fin (2 ^ levels * frame 0 + aux) → Bool),
    let hc : Fintype.card sample ≤ slots := (Fintype.card_coe sample).le.trans
      (hSample.trans hSlots)
    (∀ (j : Fin (2 ^ t)) (b : Fin (2 ^ q)),
      seed ⟨2 ^ levels * frame 0 + (wordStart + (j.val * 2 ^ q + b.val)), by
        have h := block_address_lt j b
        omega⟩ = modularBit (sturmSparseMomentWords (D := D) f p tests q t j) b) →
    (∀ j : Fin (2 ^ levels),
      let T := (recoveryChartNode signs hc 0 j.val).table
      RecoveryChildPacked ((bitSource (2 ^ levels * frame 0 + aux)).contents seed 0)
        (j.val * frame 0) slots T.pattern T.query) →
    ∀ k, k ≤ levels → ∀ j : Fin (2 ^ (levels - k)),
      let S := recoverySignNetwork q slots aux t c m D wordStart levels k
      let input := signMergeNetworkInputs levels aux frame pair k seed
      let T := (recoveryChartNode signs hc k (j.val * 2 ^ k)).table
      RecoveryChildPacked (S.contents input S.depth) (j.val * frame k) slots T.pattern T.query := by
  intro sample signs frame pair hSample seed hc hWords hLeaf k
  induction k with
  | zero =>
    intro _ j S input T
    let j' : Fin (2 ^ levels) := j.cast (by rw [Nat.sub_zero])
    have hIndex : j.val * 2 ^ 0 = j'.val := by simp only [j', Fin.val_cast, pow_zero, Nat.mul_one]
    change RecoveryChildPacked ((bitSource (2 ^ levels * frame 0 + aux)).contents seed 0)
      (j'.val * frame 0) slots
      (recoveryChartNode signs hc 0 (j.val * 2 ^ 0)).table.pattern
      (recoveryChartNode signs hc 0 (j.val * 2 ^ 0)).table.query
    rw [hIndex]
    exact hLeaf j'
  | succ k ih =>
    intro hLevel j S input T
    have hk : k < levels := Nat.lt_of_succ_le hLevel
    let prior := recoverySignNetwork q slots aux t c m D wordStart levels k
    let read := signMergeNetworkInputs levels aux frame pair k seed
    let L := recoveryPairLayout q k slots aux
    let W := pair k j.val
    let args : Fin L.seed.literalCount → Bool := fun b =>
      signMergePairArguments L.childWidth (2 ^ (levels - (k + 1))) (prior.contents read
        prior.depth) j.val b.val
    have hCount : 2 ^ (levels - k) = 2 ^ (levels - (k + 1)) * 2 := by
      rw [show levels - k = levels - (k + 1) + 1 by omega, pow_succ]
    let iL : Fin (2 ^ (levels - k)) := ⟨2 * j.val, by rw [hCount]; have := j.isLt; omega⟩
    let iR : Fin (2 ^ (levels - k)) := ⟨2 * j.val + 1, by rw [hCount]; have := j.isLt; omega⟩
    let first := recoveryPairFirst k j.val
    let left := recoveryChartNode signs hc k first
    let right := recoveryChartNode signs hc k (first + 2 ^ k)
    have hsR : iR.val * 2 ^ k = first + 2 ^ k := by
      dsimp only [iR, first, recoveryPairFirst]
      rw [Nat.add_mul, Nat.one_mul]
    have hsT : j.val * 2 ^ (k + 1) = first := by
      unfold first recoveryPairFirst
      rw [pow_succ]
      ring
    have hl := ih hk.le iL
    have hr := ih hk.le iR
    dsimp only at hl hr
    rw [hsR] at hr
    obtain ⟨hL, hR⟩ := recoveryPairInput_children (q := q) (slots := slots) (aux := aux)
      (levels := levels) (r := k) prior read j.val left.table.pattern left.table.query
        right.table.pattern right.table.query hl hr
    have hWords' (a : Fin (2 ^ t)) (b : Fin (2 ^ q)) :
        L.seed.contents args 0 (2 * L.childWidth + wordStart + (a.val * 2 ^ q + b.val)) =
          modularBit (sturmSparseMomentWords (D := D) f p tests q t a) b := by
      let addr : Fin aux := ⟨wordStart + (a.val * 2 ^ q + b.val), by
        have h := block_address_lt a b
        omega⟩
      simpa only [Nat.add_assoc] using
        (recoveryPairInput_word (q := q) (slots := slots) (t := t) (c := c) (m := m) (D := D)
          (wordStart := wordStart) hk seed j addr).trans (hWords a b)
    obtain ⟨hParent, _⟩ := recoveryTensorPair_exact f p tests first wordStart hWordWidth
      hQueryCount hExp hSlots
      hPos hSquare hBits hGram hBound hSample left.table right.table left.lex right.lex args
        hL hR hWords'
    have hDim : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    have hPacked : RecoveryChildPacked (W.contents args W.depth) 0 slots T.pattern T.query := by
      unfold T
      rw [hsT]
      exact hParent.reindexFin hDim
    apply hPacked.shift
    intro b
    rw [Nat.zero_add]
    let model := recoveryNetworkShape q slots aux t c m D wordStart levels
    let hLiteral j' := (model.literalCount k hk j').trans
      (model.literalCount k hk (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ (levels - (k + 1))))).symm
    have hRead := signMergeNetwork_read (levels := levels) (aux := aux) (r := k) frame pair
      (model.width k hk) (model.depth k hk) hLiteral read j
      (model.resultCount k hk j) (show Fin (frame (k + 1)) from b)
    exact hRead.trans (W.eval_eq_contents args (b.cast (model.resultCount k hk j)))

end RelativizedClasses
