import SchubertSandwich.SchubertIntersections.PluckerBoundaryPolynomial
import SchubertSandwich.SchubertIntersections.PluckerPencilScheme

/-! # Algebraic regular regions of the common pencil

Square Jacobians are evaluated in the existing regular pivot-frame coordinates.
Boundary charts use the polynomial transverse coordinate reader in the second
factor. Their nonzero loci form one ambient open; its complement on the proper
pencil family has a Zariski-closed parameter image.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open Schubert.FinPermutation

/-- The regular open-cell incidence coordinates with the polynomial-base pencil parameter. -/
def pencilSourceCoordinates {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    PencilSourceIndex u v w → Γ(chartAmbient (Polynomial ℂ) u v w, ⊤) :=
  Sum.elim (chartAffineCoordinates (R := Polynomial ℂ) u v w)
    (fun _ => chartScalarMap (R := Polynomial ℂ) u v w Polynomial.X)

/-- The endpoint coordinates read the second frame by its transverse polynomial inverse. -/
def boundarySourceCoordinates {n : ℕ} (u y w : Equiv.Perm (Fin n)) (p q : Fin n) :
    BoundaryPencilSourceIndex u y w → Γ(chartAmbient (Polynomial ℂ) u y w, ⊤) :=
  let c := chartAffineCoordinates (R := Polynomial ℂ) u y w
  let M₂ := regularMatrixOfMorphism (chartFrame₂ (Polynomial ℂ) u y w)
  let xy := pluckerBoundaryCoordinates y p q (fun r s => M₂ (y r) s)
  let core := Sum.elim (fun i => c (.inl i))
    (Sum.elim xy.1 (fun i => c (.inr (.inr i))))
  Sum.elim (Sum.elim core (fun _ => xy.2))
    (fun _ => chartScalarMap (R := Polynomial ℂ) u y w Polynomial.X)

/-- The open-incidence Jacobian as a global regular function over the polynomial base. -/
def pencilJacobianSection {n : ℕ} (u v w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    Γ(chartAmbient (Polynomial ℂ) u v w, ⊤) :=
  MvPolynomial.eval₂ ((chartScalarMap (R := Polynomial ℂ) u v w).comp Polynomial.C)
    (pencilSourceCoordinates u v w) (pencilIncidenceJacobian u v w a b cut hdim)

/-- The transverse endpoint Jacobian as a global regular function on its ambient pivot chart. -/
def boundaryJacobianSection {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Γ(chartAmbient (Polynomial ℂ) u y w, ⊤) :=
  MvPolynomial.eval₂ ((chartScalarMap (R := Polynomial ℂ) u y w).comp Polynomial.C)
    (boundarySourceCoordinates u y w p q) (boundaryPencilJacobian u y w a b cut p q hb)

/-- The open-incidence region with nonzero augmented pencil Jacobian. -/
def pencilMainRegularRegion {n : ℕ} (u v w : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    Set (ambient (Polynomial ℂ) n) :=
  (chartInclusion (Polynomial ℂ) u v w) ''
    (chartAmbient (Polynomial ℂ) u v w).basicOpen (pencilJacobianSection u v w v w cut hdim)

/-- The region where the transverse second-factor Jacobian is nonzero. -/
def pencilBoundaryRegularRegion {n : ℕ} (u y w v : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Set (ambient (Polynomial ℂ) n) :=
  (chartInclusion (Polynomial ℂ) u y w) ''
    (chartAmbient (Polynomial ℂ) u y w).basicOpen
      (boundaryJacobianSection u y w v w cut p q hb)

private theorem pencilBoundary_dimension {n : ℕ}
    (u v w y : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (hs : MonkStep cut y (p, q)) (hv : v = y * Equiv.swap p q) :
    length u + length y + length w = 2 * length (Fin.revPerm : Equiv.Perm (Fin n)) := by
  have hlen : length v = length y + 1 := by rw [hv]; exact hs.2.2.2
  omega

/-- The union of all nonzero-Jacobian regions, including the endpoint's cover neighborhoods. -/
def pencilRegularRegion {n : ℕ} (u v w : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    Set (ambient (Polynomial ℂ) n) :=
  pencilMainRegularRegion u v w cut hdim ∪
    ⋃ y : Equiv.Perm (Fin n), ⋃ p : Fin n, ⋃ q : Fin n,
      ⋃ hs : MonkStep cut y (p, q), ⋃ hv : v = y * Equiv.swap p q,
        pencilBoundaryRegularRegion u y w v cut p q
          (pencilBoundary_dimension u v w y cut p q hdim hs hv)

/-- Each crossing-cover chart contributes its regular points to the full pencil region. -/
theorem pencilBoundaryRegularRegion_subset {n : ℕ} (u y w v : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n)
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (hs : MonkStep cut y (p, q)) (hv : v = y * Equiv.swap p q)
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n))) :
    pencilBoundaryRegularRegion u y w v cut p q hb ⊆ pencilRegularRegion u v w cut hdim := by
  intro z hz
  exact Or.inr (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨p,
    Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hs, Set.mem_iUnion.mpr ⟨hv, hz⟩⟩⟩⟩⟩)

/-- Nonzero chart Jacobians define one Zariski-open regular region. -/
theorem isOpen_pencilRegularRegion {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    IsOpen (pencilRegularRegion u v w cut hdim) := by
  apply IsOpen.union
  · exact (chartInclusion (Polynomial ℂ) u v w).isOpenEmbedding.isOpenMap _
      ((chartAmbient (Polynomial ℂ) u v w).basicOpen
        (pencilJacobianSection u v w v w cut hdim)).isOpen
  · apply isOpen_iUnion
    intro y
    apply isOpen_iUnion
    intro p
    apply isOpen_iUnion
    intro q
    apply isOpen_iUnion
    intro hs
    apply isOpen_iUnion
    intro hv
    exact (chartInclusion (Polynomial ℂ) u y w).isOpenEmbedding.isOpenMap _
      ((chartAmbient (Polynomial ℂ) u y w).basicOpen
        (boundaryJacobianSection u y w v w cut p q
          (pencilBoundary_dimension u v w y cut p q hdim hs hv))).isOpen

/-- The closed part of the pencil outside the union of the regular coordinate-chart regions. -/
def pencilBadIdeal {n : ℕ} (u v w : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    (ambient (Polynomial ℂ) n).IdealSheafData :=
  pencilIncidenceIdeal (Polynomial ℂ) (schubertVariety (Polynomial ℂ) n u)
      (schubertVariety (Polynomial ℂ) n v) (schubertVariety (Polynomial ℂ) n w)
      v w cut Polynomial.X ⊔
    Scheme.IdealSheafData.vanishingIdeal
      ⟨(pencilRegularRegion u v w cut hdim)ᶜ,
        (isOpen_pencilRegularRegion u v w cut hdim).isClosed_compl⟩

/-- A bad pencil point satisfies its closed equations and lies outside every regular chart. -/
theorem mem_pencilBadIdeal_support {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (z : ambient (Polynomial ℂ) n) :
    z ∈ (pencilBadIdeal u v w cut hdim).support ↔
      z ∈ (pencilIncidenceIdeal (Polynomial ℂ) (schubertVariety (Polynomial ℂ) n u)
        (schubertVariety (Polynomial ℂ) n v) (schubertVariety (Polynomial ℂ) n w)
        v w cut Polynomial.X).support ∧ z ∉ pencilRegularRegion u v w cut hdim := by
  simp only [pencilBadIdeal, Scheme.IdealSheafData.support_sup]
  rfl

/-- Projection of the closed bad part of the pencil to its parameter scheme. -/
def pencilBadProjection {n : ℕ} (u v w : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    (pencilBadIdeal u v w cut hdim).subscheme ⟶ pairScheme (Polynomial ℂ) n :=
  (pencilBadIdeal u v w cut hdim).subschemeι ≫ parameters (Polynomial ℂ) n

/-- The bad-part projection remains proper. -/
instance isProper_pencilBadProjection {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    IsProper (pencilBadProjection u v w cut hdim) := by
  unfold pencilBadProjection parameters
  infer_instance

/-- The bad parameter image of the pencil is Zariski closed. -/
theorem isClosed_pencilBadImage {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1) :
    IsClosed (Set.range (pencilBadProjection u v w cut hdim)) :=
  (pencilBadProjection u v w cut hdim).isClosedMap.isClosed_range

end SchubertIntersections.AlgebraicIncidence
