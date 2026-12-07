import SchubertSandwich.Permanents.Orientations
import SchubertSandwich.Permanents.OrientationSubdivision

/-! # Incidence degrees of labelled graphs and their subdivisions

The degree counts the two endpoint incidences of every labelled edge. Subdivision preserves
the old degrees and gives each new edge vertex degree two.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Count the endpoint incidences at a vertex, retaining labels and counting a loop twice. -/
def orientationDegree (endpoints : E → V × V) (vertex : V) : ℕ :=
  ∑ edge, ((if (endpoints edge).1 = vertex then 1 else 0) +
    (if (endpoints edge).2 = vertex then 1 else 0))

/-- The two constant orientations partition the endpoint incidences. -/
theorem orientationDegree_eq_indegrees (endpoints : E → V × V) (vertex : V) :
    orientationDegree endpoints vertex =
      orientationIndegree endpoints (fun _ => false) vertex +
        orientationIndegree endpoints (fun _ => true) vertex := by
  simp only [orientationDegree, orientationIndegree, orientationDestination,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib]

/-- The indegree counts at most the incident endpoint incidences at every vertex. -/
theorem orientationIndegree_le_degree
    (endpoints : E → V × V) (direction : E → Bool) (v : V) :
    orientationIndegree endpoints direction v ≤ orientationDegree endpoints v := by
  unfold orientationIndegree orientationDegree
  apply Finset.sum_le_sum
  intro edge _
  cases h : direction edge <;>
    by_cases hfirst : (endpoints edge).1 = v <;>
    by_cases hsecond : (endpoints edge).2 = v <;>
    simp only [orientationDestination, h, Bool.false_eq_true, hfirst, hsecond,
      ite_true, ite_false] <;> omega

/-- The old vertices keep exactly their original endpoint incidences after subdivision. -/
theorem orientationDegree_subdivision_old (endpoints : E → V × V) (vertex : V) :
    orientationDegree (subdivisionEndpoints endpoints) (.inl vertex) =
      orientationDegree endpoints vertex := by
  simp only [orientationDegree, Fintype.sum_prod_type, Fintype.sum_bool, subdivisionEndpoints,
    Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr_ne_inl, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro edge _
  omega

/-- Each subdivision vertex is incident to its two separately labelled half-edges. -/
theorem orientationDegree_subdivision_new [DecidableEq E] (endpoints : E → V × V) (edge : E) :
    orientationDegree (subdivisionEndpoints endpoints) (.inr edge) = 2 := by
  simp only [orientationDegree, Fintype.sum_prod_type, subdivisionEndpoints, Sum.inl_ne_inr,
    ite_false, Nat.zero_add, Sum.inr.injEq]
  rw [Finset.sum_eq_single edge]
  · simp
  · intro other _ hne
    simp only [hne, ite_false, Finset.sum_const_zero]
  · simp

end Permanents
