-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointCarrier
public import TiltedIsing.Impl.Transfer.InterfaceDecoderClauses
public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement
public import TiltedIsing.Impl.Interface.InterfacePlanarLiftCubes
public import TiltedIsing.Impl.Interface.InterfaceReferenceCube

/-! # The group data of the finite-volume encoder

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the complete geometric groups of a history),
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (Corollary 6.14 [`cor:history-joint-diagonal`]: the joint limit of the tiling and its geometric history groups, with finite planar limiting groups) and
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]).  This file defines, for a complete geometric group `G` of a
history over the reference of a physical tiling `M` and a diagonal site `x`, the record
`InterfaceJointLimitGroup` of the joint carrier (`Transfer/InterfaceJointCarrier.lean`):

* the footprint of `G` is the set of quotient triangles of the faces of its enlarged pattern
  (`interfaceGroupTriangles`);
* `G` is *planar at `x`* when the connected component of the black triangle over `x` in the preimage
  of the footprint in the plane honeycomb is finite (`Interface/InterfacePlanarLift.lean`);
* the pattern is the set of black triangles of that component as offsets from `x`; the changed cubes
  of the two lower stages are the cubes of the periodic changed sets lying over the component, as
  offsets from the reference cube over `x` (`Interface/InterfaceReferenceCube.lean`); the third-stage
  columns are the physical columns of the vertical defects of `G` whose anchor site lies in the
  component, as offsets from the column of the reference cube over `x`, with the finite
  transition data of the defect configuration on that column relative to the height of the reference
  cube.  All coordinates are therefore translation covariant, which is the convention of the joint
  carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- A complete geometric group of a history over the reference of the physical tiling `M`: a finite
family of expanded components, each a finite family of base atoms. -/
abbrev InterfaceGroupOf (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  Finset (Finset (InterfaceAtomOf M))

/-- The base atoms of a group. -/
def interfaceGroupAtoms {M : RootingVolumeTorusTiling n Θ₁ Θ₂} (G : InterfaceGroupOf M) :
    Finset (InterfaceAtomOf M) :=
  G.biUnion id

/-- The footprint of a group: the quotient triangles of the faces of its enlarged pattern
(`mixedFamilyPattern enl G`). -/
def interfaceGroupTriangles {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  ↑((mixedFamilyPattern enl G).biUnion fun q => interfaceQuotientPlaquetteTriangles q.1)

/-- The cubes changed by the first stage `φ → H` in the atoms of a group. -/
def interfaceGroupFirstStageSet {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (G : InterfaceGroupOf M) : Set Cube :=
  {c | ∃ a ∈ interfaceGroupAtoms G,
    a.history.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c}

/-- The cubes changed by the second stage `H → S` in the atoms of a group. -/
def interfaceGroupSecondStageSet {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (G : InterfaceGroupOf M) : Set Cube :=
  {c | ∃ a ∈ interfaceGroupAtoms G,
    a.history.lower.finalSurface c ≠ a.history.lower.intermediate c}

/-- The finite transition data of a binary column `f` relative to the height `h₀`: the value at
`-∞` and the set of heights `k - h₀` at which the value changes between `k` and `k + 1` (empty when
there are infinitely many changes).  For the columns of a configuration with fiber ends,
`InterfaceColumnTransitionData.value` recovers `f` (`k ↦ f (k + h₀)`). -/
def interfaceColumnTransitionDataOf (f : ℤ → Bool) (h₀ : ℤ) : InterfaceColumnTransitionData where
  lowerTail := decide (∀ᶠ k in Filter.atBot, f k = true)
  heights :=
    if h : {k : ℤ | f (k + 1) ≠ f k}.Finite then h.toFinset.image (fun k => k - h₀) else ∅

/-- The physical columns of the third-stage defects of a group whose anchor site (the diagonal site
of the horizontal face of the reference over the column) lies in the planar component of the black
triangle over `x`, together with the defect carrying them. -/
def interfaceGroupThirdStageSet {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) : Set ((ℤ × ℤ) × InterfaceColumnTransitionData) :=
  {p | ∃ a ∈ interfaceGroupAtoms G, ∃ d ∈ a.history.verticalDefects, ∃ v : ℤ × ℤ,
    v ∈ axisSupportLift 2 d.support ∧
    blackVertex (interfaceColumnAnchorSite
        (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) v) ∈
      planarComponent (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) (blackVertex x) ∧
    p = (v - ((referenceCube (interfaceReferenceSurface M).1 x).1,
              (referenceCube (interfaceReferenceSurface M).1 x).2.1),
         interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k))
           (referenceCube (interfaceReferenceSurface M).1 x).2.2)}

/-- The record of a group at a site (meaningful when the group is planar at the site; the junk value
for non-planar groups is the record with empty pattern and no changes). -/
def interfaceGroupDatum {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) : InterfaceJointLimitGroup where
  pattern := planarRelativePattern (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x
  firstStageChanges := planarRelativeCubeFinset (diagonalLattice n Θ₁ Θ₂)
    (interfaceGroupTriangles enl G) (interfaceGroupFirstStageSet G) x
    (referenceCube (interfaceReferenceSurface M).1 x)
  secondStageChanges := planarRelativeCubeFinset (diagonalLattice n Θ₁ Θ₂)
    (interfaceGroupTriangles enl G) (interfaceGroupSecondStageSet G) x
    (referenceCube (interfaceReferenceSurface M).1 x)
  thirdStageColumns :=
    if h : (interfaceGroupThirdStageSet enl G x).Finite then h.toFinset else ∅
  excess := ∑ a ∈ interfaceGroupAtoms G, ⌊a.history.excess⌋₊

/-- The group meets the site `x`: the black triangle over `x` lies in the preimage of its
footprint. -/
def InterfaceGroupMeets {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) : Prop :=
  blackVertex x ∈ planarPreimage (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G)

/-- The surface datum at a site `x` of the visible groups `O`: the finite set of the records of the
groups meeting `x`, or the exceptional value `none` when one of them is not finite and planar at `x`
(it wraps the torus or leaves every finite window). -/
def interfaceSurfaceDatum {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (O : Finset (InterfaceGroupOf M)) (x : ℤ × ℤ) : InterfaceJointLimitSurface :=
  if ∀ G ∈ O.filter (fun G => InterfaceGroupMeets enl G x),
      PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x then
    some ((O.filter (fun G => InterfaceGroupMeets enl G x)).image
      (fun G => interfaceGroupDatum enl G x))
  else none

end

end TiltedIsing.Impl.Transfer

end
