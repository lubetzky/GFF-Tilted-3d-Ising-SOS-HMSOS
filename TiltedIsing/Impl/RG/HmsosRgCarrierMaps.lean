-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicTiles
public import TiltedIsing.Impl.Lozenge.PlaneFlip
public import TiltedIsing.Impl.RG.PeriodicMarkedWitnesses

/-!
# Physical HMSOS pattern carriers for the generic RG interface

The planar RG pattern is the existing finite connected `LozengePattern`
carrier (Definition 4.3 [`def:rg-admissible`]). The periodic code is the existing black-triangle
and orientation carrier `PeriodicTile`; `RGAdmissible.contains_diagonal`
provides the subgroup equality needed to view it as an RG edge orbit
(Definition 4.3 [`def:rg-admissible`]; the proof of Proposition 3.10 [`prop:periodic-witness`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open Classical

/-- A plane RG pattern selected inside a perfect HMSOS matching. The underlying
finite connected lozenge pattern is exactly the generic planar carrier. -/
def HmsosPlanePattern (M : PlaneHoneycombMatching) :=
  {P : RGPlanarPattern //
    ∀ e ∈ P.1.1, M.val e.1 = edgeOrientation e.1 e.2}

/-- Forget the ambient plane matching while retaining its generic RG pattern. -/
def hmsosPlanePatternToRG {M : PlaneHoneycombMatching} (P : HmsosPlanePattern M) :
    RGPlanarPattern := P.1

/-- The planar carrier map is injective. -/
theorem hmsosPlanePatternToRG_injective (M : PlaneHoneycombMatching) :
    Function.Injective (hmsosPlanePatternToRG : HmsosPlanePattern M → RGPlanarPattern) := by
  intro P Q h
  exact Subtype.ext h

/-- The planar carrier map preserves the number of lozenges. -/
theorem hmsosPlanePatternToRG_size (M : PlaneHoneycombMatching)
    (P : HmsosPlanePattern M) :
    rgPlanarPatternSize (hmsosPlanePatternToRG P) =
      (hmsosPlanePatternToRG P).1.1.ncard := rfl

/-- The planar carrier map preserves the source triangle support. -/
theorem hmsosPlanePatternToRG_support (M : PlaneHoneycombMatching)
    (P : HmsosPlanePattern M) :
    rgPlanarPatternSupport (hmsosPlanePatternToRG P).1 =
      rgPlanarPatternSupport P.1.1 := rfl

/-- A quotient-vertex equivalence induced by equality of the period subgroups. -/
def rgQuotientVertexEquiv {L L' : AddSubgroup HexCoord} (h : L = L') :
    QuotientHexVertex L ≃ QuotientHexVertex L' where
  toFun v := Eq.mp (congrArg QuotientHexVertex h) v
  invFun v := Eq.mpr (congrArg QuotientHexVertex h) v
  left_inv v := by cases h; rfl
  right_inv v := by cases h; rfl

/-- The quotient-vertex equivalence preserves the triangle color. -/
theorem rgQuotientVertexEquiv_color {L L' : AddSubgroup HexCoord}
    (h : L = L') (v : QuotientHexVertex L) :
    (rgQuotientVertexEquiv h v).2 = v.2 := by
  cases h
  rfl

/-- The equivalences for an equality of subgroups are mutual inverses in either order. -/
theorem rgQuotientVertexEquiv_inv_apply {L L' : AddSubgroup HexCoord}
    (h : L = L') (v : QuotientHexVertex L) :
    rgQuotientVertexEquiv h.symm (rgQuotientVertexEquiv h v) = v := by
  cases h
  rfl

/-- The quotient-vertex equivalence preserves each indexed honeycomb neighbor. -/
theorem rgQuotientVertexEquiv_neighbor {L L' : AddSubgroup HexCoord}
    (h : L = L') (v : QuotientHexVertex L) (i : Fin 3) :
    rgQuotientVertexEquiv h (quotientNeighbor L v i) =
      quotientNeighbor L' (rgQuotientVertexEquiv h v) i := by
  cases h
  rfl

/-- Physical periodic tile codes that are anchored at their black triangle. -/
abbrev HmsosPeriodicTileCode (n Θ₁ Θ₂ : ℕ+) :=
  {q : PeriodicTile n Θ₁ Θ₂ // q.1.2 = true}

/-- View a physical periodic tile code as the corresponding RG edge orbit when
the RG torus subgroup is the physical diagonal lattice. -/
noncomputable def hmsosPeriodicTileCodeEquiv (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    HmsosPeriodicTileCode n Θ₁ Θ₂ ≃ RGTorusEdgeOrbit T where
  toFun q :=
    (⟨rgQuotientVertexEquiv hL.symm q.1.1,
      (rgQuotientVertexEquiv_color hL.symm q.1.1).trans q.2⟩,
      q.1.2)
  invFun e :=
    ⟨((rgQuotientVertexEquiv hL e.1.1), e.2), by
      exact (rgQuotientVertexEquiv_color hL e.1.1).trans e.1.2⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact rgQuotientVertexEquiv_inv_apply hL.symm q.1.1
    · rfl
  right_inv e := by
    apply Prod.ext
    · apply Subtype.ext
      exact rgQuotientVertexEquiv_inv_apply hL e.1.1
    · rfl

/-- Periodic finite patterns that are valid black-anchored tile codes. -/
def HmsosPeriodicPattern (n Θ₁ Θ₂ : ℕ+) :=
  {U : Finset (PeriodicTile n Θ₁ Θ₂) // PeriodicBlackAnchored U}

/-- Encode a periodic pattern as a finite set of generic RG edge orbits. -/
noncomputable def hmsosPeriodicPatternToRGEdges (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (U : HmsosPeriodicPattern n Θ₁ Θ₂) : Finset (RGTorusEdgeOrbit T) :=
  U.1.attach.image fun q : {q : PeriodicTile n Θ₁ Θ₂ // q ∈ U.1} =>
    hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q.1, U.2 q.1 q.2⟩

/-- The periodic carrier map preserves the number of lozenges. -/
theorem hmsosPeriodicPatternToRGEdges_card (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (U : HmsosPeriodicPattern n Θ₁ Θ₂) :
    (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U).card = U.1.card := by
  classical
  unfold hmsosPeriodicPatternToRGEdges
  let f : {q : PeriodicTile n Θ₁ Θ₂ // q ∈ U.1} → RGTorusEdgeOrbit T := fun q =>
    hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q.1, U.2 q.1 q.2⟩
  have hinj : Set.InjOn
      f (U.1.attach : Set {q : PeriodicTile n Θ₁ Θ₂ // q ∈ U.1}) := by
    intro a ha b hb he
    have hcode := (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL).injective he
    have htile : a.val = b.val :=
      congrArg (fun q : HmsosPeriodicTileCode n Θ₁ Θ₂ => q.val) hcode
    exact Subtype.ext htile
  calc
    (U.1.attach.image f).card =
      U.1.attach.card := Finset.card_image_iff.mpr hinj
    _ = U.1.card := by simp

/-- The carrier map takes physical endpoint support to the RG edge-orbit
support, after applying the quotient-vertex equivalence. -/
theorem hmsosPeriodicPatternToRGEdges_support (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (U : HmsosPeriodicPattern n Θ₁ Θ₂) :
    rgTorusEdgeFamilySupport (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U) =
      (periodicPatternSupport n Θ₁ Θ₂ U.1).image (rgQuotientVertexEquiv hL.symm) := by
  classical
  have hsingle (q : HmsosPeriodicTileCode n Θ₁ Θ₂) :
      rgTorusEdgeOrbitSupport (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL q) =
        ({q.1.1, quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1.1 q.1.2} :
          Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))).image
          (rgQuotientVertexEquiv hL.symm) := by
    ext v
    simp [rgTorusEdgeOrbitSupport, rgTorusEdgeWhiteEndpoint,
      hmsosPeriodicTileCodeEquiv, rgQuotientVertexEquiv_neighbor]
  unfold hmsosPeriodicPatternToRGEdges rgTorusEdgeFamilySupport
  rw [Finset.image_biUnion]
  calc
    U.1.attach.biUnion (fun q =>
        rgTorusEdgeOrbitSupport
          (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL
            ⟨q.1, U.2 q.1 q.2⟩)) =
      U.1.attach.biUnion (fun q =>
        ({q.1.1, quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1.1 q.1.2} :
          Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))).image
          (rgQuotientVertexEquiv hL.symm)) := by
            apply Finset.biUnion_congr rfl
            intro q hq
            exact hsingle ⟨q.1, U.2 q.1 q.2⟩
    _ = Finset.image (rgQuotientVertexEquiv hL.symm)
        (U.1.biUnion fun q =>
          ({q.1, quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 q.2} :
            Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) := by
            rw [← Finset.biUnion_image]
            congr 1
            ext v
            simp [Finset.mem_biUnion]
    _ = (periodicPatternSupport n Θ₁ Θ₂ U.1).image
        (rgQuotientVertexEquiv hL.symm) := rfl

/-- Membership in the encoded periodic edge family is exactly membership in
the physical tile pattern, transported by the tile-code equivalence. -/
theorem hmsosPeriodicPatternToRGEdges_mem (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (U : HmsosPeriodicPattern n Θ₁ Θ₂) (e : RGTorusEdgeOrbit T) :
    e ∈ hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U ↔
      ∃ (q : PeriodicTile n Θ₁ Θ₂) (hq : q ∈ U.1),
        hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, U.2 q hq⟩ = e := by
  classical
  simp [hmsosPeriodicPatternToRGEdges]

/-- Encoding black-anchored periodic patterns by RG edge orbits is injective. -/
theorem hmsosPeriodicPatternToRGEdges_injective (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    Function.Injective (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL) := by
  intro U V hUV
  apply Subtype.ext
  ext q
  constructor
  · intro hq
    have hmem : hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL
        ⟨q, U.2 q hq⟩ ∈ hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U :=
      (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL U _).2 ⟨q, hq, rfl⟩
    rw [hUV] at hmem
    obtain ⟨r, hr, hcode⟩ :=
      (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL V _).1 hmem
    have hqr : q = r := by
      have hc := (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL).injective hcode.symm
      exact congrArg Subtype.val hc
    simpa [hqr] using hr
  · intro hq
    have hmem : hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL
        ⟨q, V.2 q hq⟩ ∈ hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL V :=
      (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL V _).2 ⟨q, hq, rfl⟩
    rw [← hUV] at hmem
    obtain ⟨r, hr, hcode⟩ :=
      (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL U _).1 hmem
    have hqr : q = r := by
      have hc := (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL).injective hcode.symm
      exact congrArg Subtype.val hc
    simpa [hqr] using hr

/-- Physical periodic patterns whose encoded edge families satisfy the
generic nonempty connected partial-matching conditions. -/
def HmsosPeriodicRGPattern (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :=
  {U : HmsosPeriodicPattern n Θ₁ Θ₂ //
    (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U).Nonempty ∧
    IsRGTorusEdgeMatching (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U) ∧
    ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
      (rgTorusEdgeFamilySupport
        (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U) : Set
          (QuotientHexVertex (rgPeriodLattice T.basis)))).Connected}

/-- The physical periodic carrier maps to the generic quotient-torus
pattern carrier, retaining its partial-matching and connectedness evidence. -/
noncomputable def hmsosPeriodicPatternToRG (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (U : HmsosPeriodicRGPattern T n Θ₁ Θ₂ hL) : RGTorusPattern T :=
  ⟨hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U.1,
    U.2.1, U.2.2.1, U.2.2.2⟩

/-- The periodic carrier map into RGTorusPattern is injective. -/
theorem hmsosPeriodicPatternToRG_injective (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    Function.Injective (hmsosPeriodicPatternToRG T n Θ₁ Θ₂ hL) := by
  intro U V hUV
  apply Subtype.ext
  exact hmsosPeriodicPatternToRGEdges_injective T n Θ₁ Θ₂ hL
    (congrArg Subtype.val hUV)

/-- The periodic carrier map into RGTorusPattern preserves tile count. -/
theorem hmsosPeriodicPatternToRG_size (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (U : HmsosPeriodicRGPattern T n Θ₁ Θ₂ hL) :
    rgTorusPatternSize (hmsosPeriodicPatternToRG T n Θ₁ Θ₂ hL U) = U.1.1.card := by
  exact hmsosPeriodicPatternToRGEdges_card T n Θ₁ Θ₂ hL U.1

/-- The periodic carrier map into RGTorusPattern preserves triangle support
under the quotient-vertex equivalence. -/
theorem hmsosPeriodicPatternToRG_support (T : RGTorusShape)
    (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (U : HmsosPeriodicRGPattern T n Θ₁ Θ₂ hL) :
    rgTorusPatternSupport (hmsosPeriodicPatternToRG T n Θ₁ Θ₂ hL U) =
      (periodicPatternSupport n Θ₁ Θ₂ U.1.1).image (rgQuotientVertexEquiv hL.symm) := by
  exact hmsosPeriodicPatternToRGEdges_support T n Θ₁ Θ₂ hL U.1

/-!
## Statements

### Planar carrier map

    theorem hmsosPlanePatternToRG_injective (M : PlaneHoneycombMatching) :
        Function.Injective (hmsosPlanePatternToRG : HmsosPlanePattern M → RGPlanarPattern)

* Matching carrier: M.
* Physical source pattern: HmsosPlanePattern M.
* Generic destination: RGPlanarPattern.
* Conclusion: the forgetful carrier map is injective.

    theorem hmsosPlanePatternToRG_size (M : PlaneHoneycombMatching)
        (P : HmsosPlanePattern M) :
        rgPlanarPatternSize (hmsosPlanePatternToRG P) =
          (hmsosPlanePatternToRG P).1.1.ncard

* Matching and pattern quantifiers: M and P.
* Conclusion: generic planar pattern size equals the physical finite lozenge count.

    theorem hmsosPlanePatternToRG_support (M : PlaneHoneycombMatching)
        (P : HmsosPlanePattern M) :
        rgPlanarPatternSupport (hmsosPlanePatternToRG P).1 =
          rgPlanarPatternSupport P.1.1

* Matching and pattern quantifiers: M and P.
* Conclusion: triangle support is preserved.

### Periodic carrier map

    theorem hmsosPeriodicPatternToRGEdges_card (T : RGTorusShape)
        (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (U : HmsosPeriodicPattern n Θ₁ Θ₂) :
        (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U).card = U.1.card

* T and hL identify the generic and physical period subgroups.
* Physical tile-pattern quantifier: U, with black anchors.
* Conclusion: edge-orbit card equals tile card.

    theorem hmsosPeriodicPatternToRGEdges_injective (T : RGTorusShape)
        (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
        Function.Injective (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL)

* T, physical periods, and subgroup identification: T n Θ₁ Θ₂ hL.
* Source carrier: black-anchored physical tile patterns.
* Conclusion: the finite-pattern code map is injective.

    theorem hmsosPeriodicPatternToRGEdges_support (T : RGTorusShape)
        (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (U : HmsosPeriodicPattern n Θ₁ Θ₂) :
        rgTorusEdgeFamilySupport (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U) =
          (periodicPatternSupport n Θ₁ Θ₂ U.1).image
            (rgQuotientVertexEquiv hL.symm)

* T, physical periods, and subgroup identification: T n Θ₁ Θ₂ hL.
* Physical tile-pattern quantifier: U.
* Conclusion: the endpoint triangle support is preserved through the quotient equivalence.

    theorem hmsosPeriodicPatternToRG_injective (T : RGTorusShape)
        (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
        Function.Injective (hmsosPeriodicPatternToRG T n Θ₁ Θ₂ hL)

* The physical RG-pattern carrier additionally includes proofs of nonemptiness,
  partial-matching, and connected-support conditions.
* T, n, Θ₁, Θ₂, and hL are fixed before the pattern.
* Conclusion: the map to RGTorusPattern is injective.

    theorem hmsosPeriodicPatternToRG_size (T : RGTorusShape)
        (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (U : HmsosPeriodicRGPattern T n Θ₁ Θ₂ hL) :
        rgTorusPatternSize (hmsosPeriodicPatternToRG T n Θ₁ Θ₂ hL U) = U.1.1.card

* T, physical periods, and subgroup identification: T n Θ₁ Θ₂ hL.
* Physical RG-pattern quantifier: U.
* Conclusion: RG pattern size equals physical tile count.

    theorem hmsosPeriodicPatternToRG_support (T : RGTorusShape)
        (n Θ₁ Θ₂ : ℕ+)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (U : HmsosPeriodicRGPattern T n Θ₁ Θ₂ hL) :
        rgTorusPatternSupport (hmsosPeriodicPatternToRG T n Θ₁ Θ₂ hL U) =
          (periodicPatternSupport n Θ₁ Θ₂ U.1.1).image
            (rgQuotientVertexEquiv hL.symm)

* T, physical periods, and subgroup identification: T n Θ₁ Θ₂ hL.
* Physical RG-pattern quantifier: U.
* Conclusion: generic quotient triangle support is the transported physical support.

Source carrier clauses: Definition 4.3 [`def:rg-admissible`]; torus tile code:
the proof of Proposition 3.10 [`prop:periodic-witness`]. These helper statements state the representation bridges,
not a new RGAdmissible source-node declaration.
-/

end TiltedIsing.Impl.RG

end
