import SchubertSandwich.Paper.ConditionalDecoder.TargetChartAdvice

/-! # The angular signs and domain field of a description -/

namespace Sandwich

open Complexity Encodings Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

private theorem angleCount {n : ℕ} (hn : 2 ≤ n) :
    d[n] - n * (n - 1) = n * (n + 1) := by
  have hlo : n ≤ n * n := Nat.le_mul_of_pos_right _ (by omega)
  rw [show d[n] = n * n + n * n by omega]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  omega

/-- One bit per angle, followed by the full-chart or face code. -/
def tableChartCode {n : ℕ} (chart : TargetChart n) : List Bool :=
  (List.ofFn chart.negative).drop (n * (n - 1)) ++ pairSnd chart.code

/-- The sign field contains exactly the angle signs in their original coordinate order. -/
theorem tableChartSigns_length {n : ℕ} (hn : 2 ≤ n) (chart : TargetChart n) :
    ((List.ofFn chart.negative).drop (n * (n - 1))).length = n * (n + 1) := by
  rw [List.length_drop, List.length_ofFn, angleCount hn]

/-- The face field takes just a tag, a binary index, and an endpoint bit when present. -/
theorem tableChartCode_length {n : ℕ} (hn : 2 ≤ n) (chart : TargetChart n) :
    (tableChartCode chart).length ≤ n * (n + 1) + d[n].size + 2 := by
  unfold tableChartCode
  rw [List.length_append, tableChartSigns_length hn chart, TargetChart.code, pairSnd_pair]
  cases h : chart.face with
  | none => simp; omega
  | some face =>
      obtain ⟨i, upper⟩ := face
      have hi := Nat.size_le_size i.val.isLt.le
      simp only [List.length_cons, Nat.size_eq_bits_len] at hi ⊢
      omega

/-- The internal compiler can fill unused radial sign cells with zero. -/
def TargetChart.normalizedSigns {n : ℕ} (chart : TargetChart n) : TargetChart n :=
  { chart with negative := fun i => if i.val < n * (n - 1) then false else chart.negative i }

/-- Radial signs have no effect on the map or the derivative that is taken from it. -/
theorem TargetChart.normalizedSigns_map {n : ℕ} (chart : TargetChart n)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v) :
    chart.normalizedSigns.map u v w bal = chart.map u v w bal := by
  unfold TargetChart.map
  congr 1
  funext x i
  change (if i.val < n * (n - 1) then chart.coordinate x i else
      rationalSemicircleAngle (if i.val < n * (n - 1) then false else chart.negative i)
        (chart.coordinate x i)) =
    (if i.val < n * (n - 1) then chart.coordinate x i else
      rationalSemicircleAngle (chart.negative i) (chart.coordinate x i))
  split <;> simp_all

/-- Expand the angle field only when invoking the shared internal chart compiler. -/
def unpackTableChart (rank : ℕ) (word : List Bool) : List Bool :=
  let arcs := rank * (rank + 1)
  let radii := rank * (rank - 1)
  pair (List.replicate radii false ++ word.take arcs) (word.drop arcs)

/-- Expanding a chart description restores a valid conventional chart code. -/
theorem unpackTableChart_code {n : ℕ} (hn : 2 ≤ n) (chart : TargetChart n) :
    unpackTableChart n (tableChartCode chart) = chart.normalizedSigns.code := by
  unfold unpackTableChart tableChartCode
  dsimp only
  rw [← tableChartSigns_length hn chart, List.take_left, List.drop_left]
  have size := List.length_ofFn (f := chart.negative)
  have radii : n * (n - 1) ≤ d[n] := by
    have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  unfold TargetChart.code
  rw [pairSnd_pair]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_append, List.length_replicate, List.length_drop, List.length_ofFn]
    omega
  · intro i hi hj
    simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn, TargetChart.normalizedSigns]
    by_cases h : i < n * (n - 1)
    · rw [List.getElem_append_left (by simpa only [List.length_replicate] using h),
        List.getElem_replicate, ite_eq_left h]
    · have left : (List.replicate (n * (n - 1)) false).length ≤ i := by
        rw [List.length_replicate]
        exact Nat.le_of_not_gt h
      rw [List.getElem_append_right left]
      simp only [List.getElem_drop, List.getElem_ofFn, ite_eq_right h]
      congr 1
      exact Fin.ext (by simp only [List.length_replicate]; omega)

/-- The converter reads fixed-length fields of polynomial size in the unary rank. -/
theorem unpackTableChart_mem_FP {N : List Bool → ℕ} {W : List Bool → List Bool}
    (hn : UnaryFn N) (hw : W ∈ FP) : (fun x => unpackTableChart (N x) (W x)) ∈ FP := by
  let arcs := hn.mul (hn.add (.const 1))
  let radii := hn.mul (hn.sub (.const 1))
  exact mem_FP_pair (Cobham.appendFn_mem_FP (radii.replicate_mem_FP false)
    (take_mem_FP hw arcs)) (drop_mem_FP hw arcs)

end Sandwich
