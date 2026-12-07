import SchubertSandwich.PolynomialSystems.RealBezout
import SchubertSandwich.RealAlgebraicSets.HeightMax
import SchubertSandwich.RealAlgebraicSets.Components

/-! # Component bounds from two regular height extrema -/

namespace RealAlgebraicSets

open MvPolynomial PolynomialSystems Set
open scoped Classical

variable {σ : Type*} [Fintype σ]

private theorem heightDegreeProduct (i : σ) (D : ℕ) :
    (∏ j : σ, if j = i then D else D - 1) = D * (D - 1) ^ (Fintype.card σ - 1) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- The number of components of a compact regular polynomial sublevel, with degree at most
`2 * k`, is at most `k * (2 * k - 1) ^ (card σ - 1)`. Each component uses two distinct roots. -/
theorem components_le_of_regular_height (g : MvPolynomial σ ℝ) (i : σ) (a : σ → ℝ)
    {S : Set (σ → ℝ)} (hS : S = {x | aeval x (g - linearTilt i a) ≤ a i})
    (hcomp : IsCompact S) {k : ℕ} (hg : g.totalDegree ≤ 2 * k) (hk : 0 < k)
    (hsimple : ∀ x, (∀ j, aeval x (heightSystem g i a j) = 0) →
      IsSimpleRoot (heightSystem g i a) x) :
    ENat.card (ConnectedComponents S) ≤
      (↑(k * (2 * k - 1) ^ (Fintype.card σ - 1)) : ℕ∞) := by
  classical
  let Z := {x | IsSimpleRoot (heightSystem g i a) x}
  have hroot (c : ConnectedComponents S) :
      ∃ x y : S, ConnectedComponents.mk x = c ∧ ConnectedComponents.mk y = c ∧
        x ≠ y ∧ x.val ∈ Z ∧ y.val ∈ Z := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, y, hx, hy, hxy, hxzero, hyzero⟩ :=
      heightRoots_two_in_component g i a hS hcomp hsimple z
    exact ⟨x, y, ConnectedComponents.coe_eq_coe'.mpr hx,
      ConnectedComponents.coe_eq_coe'.mpr hy, hxy, hxzero, hyzero⟩
  choose x y hx hy hne hxzero hyzero using hroot
  let point : Bool × ConnectedComponents S → S := fun p => if p.1 then x p.2 else y p.2
  have hclass (p : Bool × ConnectedComponents S) : ConnectedComponents.mk (point p) = p.2 := by
    rcases p with ⟨b, c⟩
    cases b
    · exact hy c
    · exact hx c
  let toRoot : Bool × ConnectedComponents S → Z := fun p => ⟨(point p).val, by
    rcases p with ⟨b, c⟩
    cases b
    · exact hyzero c
    · exact hxzero c⟩
  have hinj : Function.Injective toRoot := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ h
    have hp : point (b, c) = point (b', c') := Subtype.ext (congrArg (fun z : Z => z.val) h)
    have hc : c = c' := (hclass (b, c)).symm.trans ((congrArg _ hp).trans (hclass (b', c')))
    subst c'
    cases b <;> cases b' <;> first | rfl | exact (hne c hp).elim | exact (hne c hp.symm).elim
  have hbound := real_simple_roots_finite_card_le
    (heightSystem_degree_le g i a (by omega) hg)
  let : Finite Z := hbound.1.to_subtype
  let : Finite (Bool × ConnectedComponents S) := Finite.of_injective toRoot hinj
  let : Finite (ConnectedComponents S) := Finite.of_injective (fun c => (false, c))
    (fun _ _ h => congrArg Prod.snd h)
  have hc := (Nat.card_le_card_of_injective toRoot hinj).trans hbound.2
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [heightDegreeProduct, Nat.card_prod, hb, mul_assoc] at hc
  have hnat : Nat.card (ConnectedComponents S) ≤ k * (2 * k - 1) ^ (Fintype.card σ - 1) := by
    omega
  let := Fintype.ofFinite (ConnectedComponents S)
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card]
  exact_mod_cast hnat

end RealAlgebraicSets
