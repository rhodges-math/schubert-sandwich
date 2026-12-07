import SchubertSandwich.DyadicEvaluation.Products
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-!
# Common-denominator arithmetic for derivative arrays

The product rule uses only integer addition and multiplication on numerator arrays. Multiplying
their common denominators gives the rational product array, including both derivative orders.
-/

namespace DyadicEvaluation

open RationalRotations

open Complexity LinearProgramming

/-- Polynomial-time signed-word computations for every component of an integer derivative array. -/
def JetWordFn {ι : Type*} (W : List Bool → ℕ) (a : List Bool → SecondJet ι ℤ) : Prop :=
  WordFn W (fun z => (a z).value) ∧ (∀ i, WordFn W fun z => (a z).first i) ∧
    (∀ i j, WordFn W fun z => (a z).second i j)

/-- A common integer absolute-value budget for a numerator array. -/
def JetAbsBound {ι : Type*} (a : SecondJet ι ℤ) (M : ℤ) : Prop :=
  |a.value| ≤ M ∧ (∀ i, |a.first i| ≤ M) ∧ (∀ i j, |a.second i j| ≤ M)

/-- Increasing an integer numerator budget preserves the component bound. -/
theorem JetAbsBound.mono {ι : Type*} {a : SecondJet ι ℤ} {M N : ℤ}
    (ha : JetAbsBound a M) (hMN : M ≤ N) : JetAbsBound a N :=
  ⟨ha.1.trans hMN, fun i => (ha.2.1 i).trans hMN, fun i j => (ha.2.2 i j).trans hMN⟩

/-- Casting an integer numerator bound gives the corresponding real norm bound. -/
theorem JetAbsBound.cast {ι : Type*} {a : SecondJet ι ℤ} {M : ℤ} (ha : JetAbsBound a M) :
    JetBound (a.map (Int.castRingHom ℝ)) (M : ℝ) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · change |(a.value : ℝ)| ≤ (M : ℝ)
    exact_mod_cast ha.1
  · change |(a.first i : ℝ)| ≤ (M : ℝ)
    exact_mod_cast ha.2.1 i
  · change |(a.second i j : ℝ)| ≤ (M : ℝ)
    exact_mod_cast ha.2.2 i j

/-- A real norm bound on cast integers reflects to an integer numerator budget. -/
theorem JetAbsBound.of_cast {ι : Type*} {a : SecondJet ι ℤ} {M : ℤ}
    (ha : JetBound (a.map (Int.castRingHom ℝ)) (M : ℝ)) : JetAbsBound a M := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · have h := ha.1
    change |(a.value : ℝ)| ≤ (M : ℝ) at h
    exact_mod_cast h
  · have h := ha.2.1 i
    change |(a.first i : ℝ)| ≤ (M : ℝ) at h
    exact_mod_cast h
  · have h := ha.2.2 i j
    change |(a.second i j : ℝ)| ≤ (M : ℝ) at h
    exact_mod_cast h

/-- Integer derivative-array multiplication costs at most four products of the input budgets. -/
theorem JetAbsBound.mul {ι : Type*} {a b : SecondJet ι ℤ} {A B : ℤ}
    (ha : JetAbsBound a A) (hb : JetAbsBound b B) : JetAbsBound (jetMul a b) (4 * A * B) := by
  apply JetAbsBound.of_cast
  rw [jetMul_map]
  simpa only [Int.cast_mul, Int.cast_ofNat] using jetMul_bound ha.cast hb.cast

/-- Multiplying every integer numerator by one bounded integer multiplies the common budget. -/
theorem JetAbsBound.mul_const {ι : Type*} {a : SecondJet ι ℤ} {A c C : ℤ}
    (ha : JetAbsBound a A) (hc : |c| ≤ C) : JetAbsBound (a.map fun x => x * c) (A * C) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha.1
  have hm {v : ℤ} (hv : |v| ≤ A) : |v * c| ≤ A * C := by
    rw [abs_mul]
    exact mul_le_mul hv hc (abs_nonneg _) hA
  exact ⟨hm ha.1, fun i => hm (ha.2.1 i), fun i j => hm (ha.2.2 i j)⟩

/-- Negating an integer numerator array preserves its absolute-value budget. -/
theorem JetAbsBound.neg {ι : Type*} {a : SecondJet ι ℤ} {A : ℤ}
    (ha : JetAbsBound a A) : JetAbsBound (a.map Neg.neg) A := by
  exact ⟨by simpa only [SecondJet.map, abs_neg] using ha.1,
    fun i => by simpa only [SecondJet.map, abs_neg] using ha.2.1 i,
    fun i j => by simpa only [SecondJet.map, abs_neg] using ha.2.2 i j⟩

/-- Integer derivative-array multiplication preserves polynomial-time word computation. -/
theorem JetWordFn.mul {ι : Type*} {W : List Bool → ℕ}
    {a b : List Bool → SecondJet ι ℤ} (ha : JetWordFn W a) (hb : JetWordFn W b) :
    JetWordFn W (fun z => jetMul (a z) (b z)) := by
  refine ⟨ha.1.mul hb.1, fun i => ?_, fun i j => ?_⟩
  · exact ((ha.2.1 i).mul hb.1).add (ha.1.mul (hb.2.1 i))
  · exact ((((ha.2.2 i j).mul hb.1).add ((ha.2.1 i).mul (hb.2.1 j))).add
      ((ha.2.1 j).mul (hb.2.1 i))).add (ha.1.mul (hb.2.2 i j))

/-- Multiplying every numerator component by a polynomial-time integer preserves computation. -/
theorem JetWordFn.mul_const {ι : Type*} {W : List Bool → ℕ}
    {a : List Bool → SecondJet ι ℤ} {c : List Bool → ℤ}
    (ha : JetWordFn W a) (hc : WordFn W c) :
    JetWordFn W (fun z => (a z).map fun x => x * c z) :=
  ⟨ha.1.mul hc, fun i => (ha.2.1 i).mul hc, fun i j => (ha.2.2 i j).mul hc⟩

/-- Negating every numerator component preserves polynomial-time word computation. -/
theorem JetWordFn.neg {ι : Type*} {W : List Bool → ℕ}
    {a : List Bool → SecondJet ι ℤ} (ha : JetWordFn W a) :
    JetWordFn W (fun z => (a z).map Neg.neg) :=
  ⟨ha.1.neg, fun i => (ha.2.1 i).neg, fun i j => (ha.2.2 i j).neg⟩

/-- Integer common-denominator product arrays decode to the product of rational arrays. -/
theorem jetMul_int_quotient {ι : Type*} (a b : SecondJet ι ℤ) (d e : ℤ) :
    (jetMul a b).map (fun n => (n : ℚ) / ((d : ℚ) * e)) =
      jetMul (a.map fun n => (n : ℚ) / d) (b.map fun n => (n : ℚ) / e) := by
  ext <;> simp only [SecondJet.map, jetMul, Int.cast_add, Int.cast_mul,
    add_div, div_mul_div_comm]

end DyadicEvaluation
