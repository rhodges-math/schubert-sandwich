import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Chart.Packed
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.TruthInput
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.UniformChart

/-! # Exact chart decoding from the carried sparse moment words -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

/-- The same balanced root recovery applies to any previous base dimension. -/
theorem sparseRecoveryChart_of_words {a n d q t c levels slots bound : ℕ}
    (g : Fin a → MvPolynomial (Fin n) ℝ) (s : SamplingShape a n d)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool) (rowStart : ℕ)
    (hQueryCount : augmentedSturmChartQueryCount a n d ≤ 2 ^ t)
    (hExp : 2 * sparseProjectionTestCount a n d ≤ 2 ^ c)
    (hLevels : sparseProjectionTestCount a n d ≤ 2 ^ levels)
    (hSlots : sampleFactorBound n d ≤ slots) (hPos : 0 < slots)
    (hSquare : slots * slots + 1 ≤ 2 ^ q)
    (hBits : (slots * slots + bound) * (slots * slots) + 1 < 2 ^ q)
    (hGram : (slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1 < 2 ^ q)
    (hBound : sampleFactorBound n d ≤ 2 ^ bound)
    (hLeaf : 3 + 1 ≤ 2 ^ q) (hLeafBits : (3 + bound) * 3 + 1 < 2 ^ q)
    (hWords :
      let chart := ((samplingShapeOrdinal a n d).index s).val
      let F := augmentedSturmChartWordFrame source a n d q t rowStart chart
      let tests := fun j : Fin (sparseProjectionTestCount a n d) =>
        samplingRootTestPolynomial g s ((samplingSparseTestOrdinal a n d).index.symm j)
      ∀ (j : Fin (2 ^ t)) (bit : Fin (2 ^ q)),
        F.contents input F.depth (0 + (j.val * 2 ^ q + bit.val)) =
          modularBit (sturmSparseMomentWords (D := sampleFactorBound n d)
            (RingHom.id ℝ) (sampleParameterPolynomial g s) tests q t j) bit) :
    let chart := ((samplingShapeOrdinal a n d).index s).val
    let out := augmentedSparseRecoveryChart source a n d q t c levels slots rowStart chart
    (∀ bit : Fin (2 ^ q), out.contents input out.depth bit.val =
      modularBit ((sampleParameterPolynomial g s).roots.toFinset.card : ZMod (2 ^ (2 ^ q))) bit) ∧
    SamplingRecoveredRows g s slots (fun i => out.contents input out.depth (2 ^ q + i)) := by
  intro chart out
  let m := sparseProjectionTestCount a n d
  let D := sampleFactorBound n d
  let ord := samplingSparseTestOrdinal a n d
  let p := sampleParameterPolynomial g s
  let tests : Fin m → Polynomial ℝ := fun j => samplingRootTestPolynomial g s (ord.index.symm j)
  let W := augmentedSturmChartWordBank (bitSource source.width) a n d q t rowStart chart
  let F := augmentedSturmChartWordFrame source a n d q t rowStart chart
  let fixed := recoveryChartRootRegisters F q t c m D levels slots 0
  let root := recoveryVariableChartRoot F q t c m D levels slots 0
  have hWordWidth : 0 + 2 ^ t * 2 ^ q ≤ F.width := by
    rw [Nat.zero_add]
    change W.resultCount ≤ F.width
    exact W.resultCount_le.trans (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
  have hCap : p.roots.toFinset.card ≤ D :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (sampleParameterPolynomial_degree_le g s))
  have hCap' : (p.map (RingHom.id ℝ)).roots.toFinset.card ≤ D := by rwa [Polynomial.map_id]
  have data := recoveryChartRootRegisters_packed (S := F) (levels := levels) (wordStart := 0)
    input (RingHom.id ℝ) p tests hWordWidth
    hQueryCount hExp hSlots hPos hSquare hBits hGram hBound hLeaf hLeafBits hCap' hWords
  let signs := fun x : p.roots.toFinset => fun j : Fin m => SignType.sign ((tests j).eval x.val)
  let T := (recoveryChartNode signs ((Fintype.card_coe p.roots.toFinset).le.trans (hCap.trans
    hSlots)) levels 0).table
  let Packed (parameter : Polynomial ℝ) (targets : Fin m → Polynomial ℝ) : Prop :=
    let roots := parameter.roots.toFinset
    ∀ hSize : roots.card ≤ D,
      let profile := fun x : roots => fun j => SignType.sign ((targets j).eval x.val)
      let table := (recoveryChartNode profile ((Fintype.card_coe roots).le.trans (hSize.trans
        hSlots)) levels 0).table
      RecoveryChildPacked (fixed.contents input fixed.depth) 0 slots table.pattern table.query
  have hPacked : Packed (p.map (RingHom.id ℝ)) (fun j => (tests j).map (RingHom.id ℝ)) :=
    fun _ => data
  have hParamId : p.map (RingHom.id ℝ) = p := Polynomial.map_id
  have hTestId : (fun j : Fin m => (tests j).map (RingHom.id ℝ)) = tests :=
    funext (fun _ => Polynomial.map_id)
  have hFixed : RecoveryChildPacked (fixed.contents input fixed.depth) 0 slots T.pattern T.query :=
    (Eq.mp (congrArg₂ Packed hParamId hTestId) hPacked) hCap
  have hs : slots ≤ 2 ^ q := (Nat.le_mul_of_pos_right slots hPos).trans ((Nat.le_succ
    _).trans hSquare)
  let frame := fun r => (recoveryPairLayout q r slots F.width).childWidth
  let pair := recoveryNetworkPair q slots F.width t c m D 0
  have hResult : fixed.resultCount = frame levels + F.width := by
    change (signMergeNetwork levels F.width frame pair levels).resultCount = _
    rw [signMergeNetwork_resultCount, Nat.sub_self, pow_zero, Nat.one_mul]
  have hData : RecoveryChildPacked (root.contents input root.depth) 0 slots T.pattern T.query := by
    apply hFixed.shift
    intro i
    have hi : i.val < fixed.resultCount := i.isLt.trans_le (hResult.symm ▸ Nat.le_add_right _ _)
    simp only [Nat.zero_add]
    exact recoveryVariableChartRoot_prefix F q t c m D levels slots 0 input ⟨i.val, hi⟩
  have hRootWidth : slots * (2 ^ levels * 2 + 1) ≤ root.width := by
    have hRoot : root.resultCount = frame levels + F.width := rfl
    have h := hRoot ▸ root.resultCount_le
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)
  exact recoveryChartOutput_of_padded (g := g) (s := s) (q := q) hLevels T root input hSlots hs
    hRootWidth hData

end PolynomialSystems
