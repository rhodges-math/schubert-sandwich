import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.RationalSturm
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.PrefixSigns

/-! # Signed queries through determinants and parity prefix products -/

namespace PolynomialSystems

open Polynomial
open scoped BigOperators

private theorem zipWith_map_same {A B C D : Type*} (f : A → B) (g : A → C) (h : B → C → D)
    (xs : List A) : List.zipWith h (xs.map f) (xs.map g) = xs.map (fun x => h (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

end PolynomialSystems
