import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Layout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAppend

/-! # Active rows and the exponent vectors of the candidate tensor packet -/

namespace RelativizedClasses

open PolynomialSystems

/-- A rectangular tensor row is active when both of its child indices lie below their true table
sizes. -/
def recoveryTensorPresent (L : SignMergePairLayout) (l r row : ℕ) : Bool :=
  if h : row < L.slots * L.slots then
    let ij := signTensorPair (⟨row, h⟩ : Fin (L.slots * L.slots))
    decide (ij.1.val < l ∧ ij.2.val < r)
  else false

/-- Concatenate the child exponent vectors at an active tensor row and return zeros for padding. -/
def recoveryTensorPowers {l r k : ℕ} (L : SignMergePairLayout)
    (eL : Fin l → Fin (2 ^ k) → Fin 3) (eR : Fin r → Fin (2 ^ k) → Fin 3) (row : ℕ) :
    Fin (2 ^ k + 2 ^ k) → Fin 3 :=
  if h : row < L.slots * L.slots then
    let pair := signTensorPair (⟨row, h⟩ : Fin (L.slots * L.slots))
    if hActive : pair.1.val < l ∧ pair.2.val < r then
      ternaryQueryAppend (eL ⟨pair.1.val, hActive.1⟩) (eR ⟨pair.2.val, hActive.2⟩)
    else fun _ => 0
  else fun _ => 0

end RelativizedClasses
