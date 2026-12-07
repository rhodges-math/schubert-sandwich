import SchubertSandwich.RelativizedClasses.CircuitIteration.DnfGateEncoding

/-! # The dense orbit format for arithmetic DNF circuits -/

namespace RelativizedClasses.CircuitIteration

open Complexity Encodings LinearProgramming

/-- Emit all gate words in row-major layer order with one delimiter for each word. -/
def encodedDnfBody (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit) : List Bool :=
  let width := dnfWidth n rows
  (List.range ((slots + 2 + rows) * width)).flatMap fun j =>
    pair (encodedDnfGate n rows slots lit (j / width) (j % width)) []

/-- Write the full circuit orbit with its state word and accept coordinate. -/
def encodedDnfOrbit (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (start : List Bool) (accept : ℕ) : List Bool :=
  let depth := slots + 2 + rows
  let width := dnfWidth n rows
  let dims := pair n.bits (pair n.bits (pair depth.bits width.bits))
  pair (pair dims (pair (List.replicate (depth * width) true) (encodedDnfBody n rows slots lit)))
    (pair start accept.bits)

/-- Use identical state widths before and after applying the DNF. -/
def dnfOrbitInstance (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (start : Fin n → Bool) (accept : Fin n) : OrbitInstance :=
  ⟨dnfCircuit n rows slots lit, rfl, start, accept⟩

private theorem encodedDnfBody_bits (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (start : Fin n → Bool) (accept : Fin n) :
    encodedDnfBody n rows slots lit =
      bitstringListBody (dnfOrbitInstance n rows slots lit start accept).gateCodes := by
  let f := fun j : ℕ => encodedDnfGate n rows slots lit
    (j / dnfWidth n rows) (j % dnfWidth n rows)
  have hgates : (dnfOrbitInstance n rows slots lit start accept).gateCodes =
      (List.range ((slots + 2 + rows) * dnfWidth n rows)).map f := by
    unfold OrbitInstance.gateCodes
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, List.length_range]
      rfl
    · intro j hj _
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hb : j < (slots + 2 + rows) * dnfWidth n rows := by
        rw [List.length_ofFn] at hj
        exact hj
      let ij : Fin ((slots + 2 + rows) * dnfWidth n rows) := ⟨j, hb⟩
      let wire := ij.modNat
      change (dnfGate n rows slots lit (j / dnfWidth n rows) wire).code = f j
      exact (encodedDnfGate_code n rows slots lit (j / dnfWidth n rows) wire).symm
  rw [hgates, bitstringListBody, List.flatMap_map]
  rfl

/-- The uniform writer produces the canonical orbit encoding. -/
theorem encodedDnfOrbit_code (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (start : Fin n → Bool) (accept : Fin n) :
    encodedDnfOrbit n rows slots lit (List.ofFn start) accept.val =
      (dnfOrbitInstance n rows slots lit start accept).code := by
  rw [encodedDnfOrbit, OrbitInstance.code, bitstringListCode,
    encodedDnfBody_bits n rows slots lit start accept]
  simp only [OrbitInstance.gateCodes, List.length_ofFn]
  rfl

/-- From polynomial-time tags and addresses, write a single dense orbit description in FP. -/
theorem encodedDnfOrbit_mem_FP {N R K A : List Bool → ℕ}
    {Lit : List Bool → ℕ → ℕ → ℕ → InputBit} {Start : List Bool → List Bool}
    (hN : UnaryFn N) (hR : UnaryFn R) (hK : UnaryFn K) (hA : UnaryFn A)
    (hStart : Start ∈ FP)
    (hLit : ∀ {Z : List Bool → List Bool} {P T S : List Bool → ℕ},
      Z ∈ FP → UnaryFn P → UnaryFn T → UnaryFn S →
        InputBitFn (fun x => Lit (Z x) (P x) (T x) (S x))) :
    (fun x => encodedDnfOrbit (N x) (R x) (K x) (Lit x) (Start x) (A x)) ∈ FP := by
  have hwidth := dnfWidth_unary hN hR
  have hdepth := (hK.add (UnaryFn.const 2)).add hR
  have hcount := hdepth.mul hwidth
  have hwidth' := hwidth.comp pairFst_mem_FP
  have hgate := encodedDnfGate_mem_FP
    (Lit := fun z => Lit (pairFst z))
    (hN.comp pairFst_mem_FP) (hR.comp pairFst_mem_FP) (hK.comp pairFst_mem_FP)
    (UnaryFn.index.div hwidth') (UnaryFn.index.mod hwidth') (hLit pairFst_mem_FP)
  have hbody := flatMap_range_mem_FP' (e := fun z j =>
    pair (encodedDnfGate (N z) (R z) (K z) (Lit z)
      (j / dnfWidth (N z) (R z)) (j % dnfWidth (N z) (R z))) []) hcount
    (mem_FP_pair hgate (constFn_mem_FP []))
  have htable := mem_FP_pair hcount.mem_FP hbody
  have hdims := mem_FP_pair (bits_mem_FP hN) (mem_FP_pair (bits_mem_FP hN)
    (mem_FP_pair (bits_mem_FP hdepth) (bits_mem_FP hwidth)))
  exact mem_FP_pair (mem_FP_pair hdims htable) (mem_FP_pair hStart (bits_mem_FP hA))

end RelativizedClasses.CircuitIteration
