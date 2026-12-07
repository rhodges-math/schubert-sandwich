import SchubertSandwich.Paper.ConditionalBox.SlabIntervals
import SchubertSandwich.Paper.TargetPrefix.ChartCode
import SchubertSandwich.Paper.DyadicBitRequest
import SchubertSandwich.RelativizedClasses.NatOracleMachine

/-! # The oracle-machine statement of the endpoint lemma -/

namespace Sandwich

open Complexity Encodings RelativizedClasses Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

/-- The one-step membership, charged query tape and dyadic bit conventions of Section 6.3. -/
theorem endpointOracleConventions : (by
    classical
    exact
      (∀ {k : ℕ} (machine : NatOracleMachine k) (A : Set ℕ) (c : Cfg k machine.program.Q),
        c.state ≠ machine.program.qhalt → machine.queryState c.state = true →
        ∀ bits, (c.work machine.queryTape).HasOutput bits →
          machine.step A c = some {c with
            state := (machine.afterQuery c.state (decide (Nat.fromBitsLE bits.reverse ∈ A)))}) ∧
      (∀ {k : ℕ} (machine : NatOracleMachine k) {A : Set ℕ} {x : List Bool} {v : Bool} {S : ℕ},
        machine.decidesBitWithin A x v S → ∀ c, machine.reaches A (machine.program.initCfg x) c →
          (c.work machine.queryTape).head ≤ S) ∧
      ∀ (numerator : ℤ) (μ : ℕ),
        DyadicBitRequest.sign.read numerator μ = decide (numerator < 0) ∧
        ∀ j : ℤ, (DyadicBitRequest.digit j).read numerator μ =
          if j ≤ μ then numerator.natAbs.testBit ((μ : ℤ) - j).toNat else false) := by
  classical
  refine ⟨fun M A c alive h bits out => M.step_query A c alive h bits out, ?_, ?_⟩
  · intro _ M _ _ _ _ h _ hc
    exact M.queryHead_le h hc
  · intro numerator μ
    refine ⟨rfl, fun j => ?_⟩
    simp only [DyadicBitRequest.read, sub_nonneg]

/-- Membership describes exactly the one bits at positive positions before the current start. -/
def endpointPrefixOracle {L : ℕ} (start : ℕ) (table : Fin L → Bool) : Set ℕ :=
  {r | ∃ i : Fin L, r = i.val + 1 ∧ r < start ∧ table i = true}

/-- A valid query reads exactly the earlier position. An address outside the prefix
gets zero without making a recursive table call. -/
theorem endpointPrefixOracle_reply {L : ℕ} (start : ℕ) (table : Fin L → Bool) (r : ℕ) :
    (r ∈ endpointPrefixOracle start table) ↔
      if h : 1 ≤ r ∧ r < start ∧ r ≤ L then table ⟨r - 1, by omega⟩ = true else False := by
  by_cases h : 1 ≤ r ∧ r < start ∧ r ≤ L
  · rw [dite_eq_left h]
    constructor
    · rintro ⟨i, he, _, value⟩
      have hi : (⟨r - 1, by omega⟩ : Fin L) = i := Fin.ext (by change r - 1 = i.val; omega)
      rw [hi]
      exact value
    · intro value
      exact ⟨_, (Nat.sub_add_cancel h.1).symm, h.2.1, value⟩
  · rw [dite_eq_right h, iff_false]
    rintro ⟨i, he, prior, _⟩
    have valid := i.isLt
    exact h (by omega)

/-- The endpoint query carries the chart and bins, followed by the start and the three indices.
The table is available through the oracle. -/
def encodeEndpointBit {n L : ℕ} (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (bins : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (start polynomial root : ℕ) (request : DyadicBitRequest) : List Bool :=
  pair (unaryList n) (pair L.bits (pair (fixedPermutationBits ![u, v, w]) (pair (tableChartCode
    chart)
    (pair (targetBinCode bins) (pair start.bits (pair polynomial.bits
      (pair root.bits request.code)))))))

/-- The readout contract includes the accuracy and size of the common pair of component indices.
The approximant is `numerator / 2 ^ (μ + 2)`: Neff's algorithm is run with requested accuracy
`2 ^ (-μ)`, and its outputs have binary point `μ + 2`. The caller chooses the operational
semantics and which digit requests it needs. -/
def EndpointReadoutBy (b : Polynomial ℕ)
    (reads : ℕ → DyadicBitRequest → Set ℕ → List Bool → Bool → ℕ → Prop) : Prop :=
  ∃ power : ℕ,
    ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell →
      let L := 2 ^ ell
      let spacing := b.eval n
      Nat.clog 2 (100 * n) + 4 ≤ spacing →
      let μ := spacing * d[n] * L + 6
      let τ := encodedTargetRadius spacing d[n] L
      ∀ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
        (chart : TargetChart n) (table : Fin L → Bool) (start : Fin L)
        (bins : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)),
        (∃ i, (bins i).val = 0) →
        ∀ j ∈ (targetScoreOrder (fun i => (bins i).val) (start.val + 1)).head?,
          let slab := targetPrefixSlab spacing (start.val + 1) table bins j
          let J := slab.admissibleProjection chart (chart.map u v w bal) τ
          ∀ y ∈ J, ∃ (polynomial root : ℕ) (numerator : ℤ),
            polynomial.size ≤ (n + ell) ^ power ∧ root.size ≤ (n + ell) ^ power ∧
            |(numerator : ℝ) / (2 : ℝ) ^ (μ + 2) - sInf (connectedComponentIn J y)| ≤
              1 / (2 : ℝ) ^ (spacing * d[n] * L + 5) ∧
            ∀ request : DyadicBitRequest,
              reads μ request (endpointPrefixOracle (start.val + 1) table)
                (encodeEndpointBit u v w chart bins (start.val + 1) polynomial root request)
                (request.read numerator (μ + 2)) ((n + ell) ^ power)

/-- The readout model and the admissible requests are parameters of the shared endpoint contract. -/
def EndpointReadout (b : Polynomial ℕ) (runs : Set ℕ → List Bool → Bool → ℕ → Prop)
    (admissible : ℕ → DyadicBitRequest → Prop) : Prop :=
  EndpointReadoutBy b (fun μ request oracle input answer space =>
    admissible μ request → runs oracle input answer space)

/-- A single construction of the endpoint approximants may certify several readout models. -/
theorem EndpointReadoutBy.mono {b : Polynomial ℕ}
    {p q : ℕ → DyadicBitRequest → Set ℕ → List Bool → Bool → ℕ → Prop} (h : EndpointReadoutBy b p)
    (imply : ∀ μ request A input bit space, p μ request A input bit space →
      q μ request A input bit space) : EndpointReadoutBy b q := by
  obtain ⟨power, correct⟩ := h
  refine ⟨power, ?_⟩
  intro n ell hn hell L spacing hg μ τ u v w bal chart table start bins zero j hj slab J y hy
  obtain ⟨polynomial, root, numerator, pp, rp, approximate, run⟩ :=
    correct hn hell hg u v w bal chart table start bins zero j hj y hy
  exact ⟨polynomial, root, numerator, pp, rp, approximate, fun request => imply _ _ _ _ _ _ (run
    request)⟩

/-- Lemma 6.27 for a fixed polynomial with spacing as in (6.22a). The same oracle machine
handles every component, choice of chart, prefix and bit request. -/
def EndpointBitSpecification (b : Polynomial ℕ) : Prop :=
  ∃ (tapes : ℕ) (machine : NatOracleMachine tapes),
    EndpointReadoutBy b (fun _ _ => machine.decidesBitWithin)

/-- TableBit only asks for digits with a nonnegative position at most the working precision. -/
def tableDigitRequest (precision : ℕ) : DyadicBitRequest → Prop
  | .sign => True
  | .digit j => 0 ≤ j ∧ j ≤ precision

end Sandwich
