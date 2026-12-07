import SchubertSandwich.RelativizedClasses.CircuitIteration.InitialConfiguration
import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionCoding
import SchubertSandwich.RelativizedClasses.CircuitIteration.BoundedMachineOrbit
import SchubertSandwich.RelativizedClasses.Lengths

/-! # The dense circuit orbit language is PSPACE-complete -/

namespace RelativizedClasses.CircuitIteration

open Complexity

/-- The literal table is polynomial-time effective in all its numeric indices. -/
private theorem windowLiteral_effective {k : ℕ} (M : TM k)
    {W P R S : List Bool → ℕ}
    (hW : UnaryFn W) (hP : UnaryFn P) (hR : UnaryFn R) (hS : UnaryFn S)
    (hpos : ∀ x, 0 < W x) :
    InputBitFn (fun x => windowLiteral M (W x) (P x) (R x) (S x)) :=
  InputBitFn.ite (FPPred.lt hS (UnaryFn.const (guardLength k)))
    (guardLiteral_effective M hW hR hS hpos)
    (outputLiteral_effective M hW hP hR (hS.sub (UnaryFn.const (guardLength k))) hpos)

/-- A fixed Turing machine's bounded orbit instance is polynomial-time writable in its input
and the unary window width. The accepting coordinate is the first configuration bit. -/
theorem windowOrbitCode_mem_FP {k : ℕ} (M : TM k) {W : List Bool → ℕ}
    {Input : List Bool → List Bool} (hW : UnaryFn W) (hInput : Input ∈ FP)
    (hpos : ∀ x, 0 < W x) :
    (fun x => windowOrbitCode M (W x) (Input x)) ∈ FP :=
  encodedDnfOrbit_mem_FP (windowStateWidth_unary M hW)
    ((UnaryFn.const (readTupleCount M)).mul (hW.pow_const (k + 2)))
    (UnaryFn.const (guardLength k + 2)) (UnaryFn.const 0)
    (windowInitialBits_mem_FP M hW hInput)
    (fun hZ hP hR hS => windowLiteral_effective M (hW.comp hZ) hP hR hS (fun _ => hpos _))

/-- Every polynomial-space decider reduces to the orbit of a bounded-window successor circuit. -/
theorem circuitOrbit_pspaceHard {language : Language} (h : language ∈ PSPACE) :
    ManyOneReduces language CircuitOrbit := by
  obtain ⟨_, k, M, S, hdec, hS⟩ := Set.mem_iUnion.mp h
  obtain ⟨bound, hb⟩ := BigO.pow_polynomial_bound hS
  let W (x : List Bool) := x.length + bound.eval x.length + 2
  have hW : UnaryFn W :=
    ((UnaryFn.length id_mem_FP).add (polynomialLength_unary bound)).add (UnaryFn.const 2)
  refine ⟨⟨fun x => windowOrbitCode M (W x) x,
    windowOrbitCode_mem_FP M hW id_mem_FP (fun x => by dsimp only [W]; omega), ?_⟩⟩
  intro x
  have hspace : ∀ c, M.reaches (M.initCfg x) c →
      c.WithinDecisionSpace x.length (bound.eval x.length) := by
    intro c hr
    have hs := hdec.1 x c hr
    exact ⟨⟨fun j => (hs.1.1 j).trans (hb _), by have := hs.1.2; have := hb x.length; omega⟩,
      by have := hs.2; have := hb x.length; omega⟩
  have hfit : ∀ c, M.reaches (M.initCfg x) c → FitsTableauWindow c (W x) :=
    fun _ hc => fitsTableauWindow_of_spaceBound hspace hc
  rw [windowOrbitCode_code, circuitOrbit_code, windowOrbit_accepts M x
    (by dsimp only [W]; omega) hfit]
  obtain ⟨c, hc, hhalt, hy, hn⟩ := hdec.2 x
  constructor
  · exact fun h => ⟨c, hc, hhalt, hy h⟩
  · rintro ⟨f, hf, hh, ho⟩
    by_contra h
    have he : f = c := TM.halted_unique hf hc hh hhalt
    rw [he, hn h] at ho
    contradiction

/-- The dense circuit orbit language is complete for PSPACE under polynomial-time many-one maps. -/
theorem circuitOrbit_pspaceComplete : PSPACEComplete CircuitOrbit :=
  ⟨circuitOrbit_mem_PSPACE, fun _ h => circuitOrbit_pspaceHard h⟩

end RelativizedClasses.CircuitIteration
