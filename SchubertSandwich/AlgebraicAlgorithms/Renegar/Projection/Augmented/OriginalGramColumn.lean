import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalGramInput
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.CoefficientPrefixRouting
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.ResultantAddresses

/-! # Read a single coefficient in the pencil variable into the base polynomial bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The low digit is fixed at the requested pencil coefficient. -/
def originalGramColumnGate (q base count k stride wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let j := wire / N
  if j < count then .copy ((k + base * j) * stride + wire % N) else .constant false

/-- The gate selecting a coefficient column of the original Gram pencil is polynomial-time
addressable. -/
theorem originalGramColumnGate_directory {q base count k stride wire : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat base) (hc : DirectoryNat count)
    (hk : DirectoryNat k) (hs : DirectoryNat stride) (hw : DirectoryNat wire) :
    DirectoryGate (fun x => originalGramColumnGate (q x) (base x) (count x) (k x) (stride x)
      (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let j := hw.div N
  exact .branch (j.lt hc) (.copy (((hk.add (hb.mul j)).mul hs).add (hw.mod N))) (.constant false)

/-- The strided determinant coefficients and all padding give the selected base polynomial. -/
theorem originalGramColumnGate_read {q vars base k stride : ℕ} (hBase : 1 < base)
    (p : MvPolynomial (Fin vars) ℤ) (hDegree : p.totalDegree < base) (read : ℕ → Bool)
    (hCoeff : ∀ (e : Fin vars →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      read (radixExponent base (e.cons k) * stride + bit.val) = modularBit (p.coeff e : Word q) bit)
    (wire : Fin (2 ^ q * 2 ^ q)) :
    (originalGramColumnGate q base (base ^ vars) k stride wire.val).eval read =
      polynomialPrefixBits (radixWordPolynomial base p) wire := by
  let N := 2 ^ q
  let bank (w : ℕ) := read ((k + base * (w / N)) * stride + w % N)
  have hBank (e : Fin vars →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin N) :
      bank (radixExponent base e * N + bit.val) = modularBit (p.coeff e : Word q) bit := by
    let i : Fin (base ^ vars) := ⟨radixExponent base e, radixExponent_lt hBase e he⟩
    change read ((k + base * ((i.val * N + bit.val) / N)) * stride + (i.val * N + bit.val) % N) = _
    rw [block_address_div i bit, block_address_mod i bit, ← radixExponent_cons]
    exact hCoeff e he bit
  refine Eq.trans ?_ (coefficientPrefixRoute_eval hBase p hDegree N bank hBank wire)
  have hIndex : wire.val / N * N + wire.val % N = wire.val := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod wire.val N
  by_cases h : wire.val / N < base ^ vars
  · simp only [originalGramColumnGate, coefficientPrefixRoute, h, ite_true, AddressedGate.eval,
    hIndex, bank, N]
  · simp only [originalGramColumnGate, coefficientPrefixRoute, h, ite_false, AddressedGate.eval, N]

end RelativizedClasses
