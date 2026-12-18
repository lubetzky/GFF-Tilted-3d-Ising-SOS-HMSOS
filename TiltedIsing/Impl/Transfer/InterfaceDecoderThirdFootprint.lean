-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderAgreement
public import TiltedIsing.Impl.Transfer.InterfaceDecoderThirdColumn

/-! # The anchor triangle of a third-stage column lies in the footprint of its group

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]: "At most one third-stage defect `δ` changes column `z`. If present, it has `z ∈ D_δ` and hence `p_z ∈ F_δ`,
so the group at `p_z` records all transitions in the column") and §3.3.3 [`sec:interface-components`] (the assigned footprint `F_delta` of a third-stage
defect: the reference faces of the two-square neighbourhood of its support).  For a graph reference
`phi` and a column `v` in the support lift of a vertical defect of an atom, the horizontal reference
face over `v` (the top face of the highest occupied cube of the column) belongs to the footprint of
the atom, and its black triangle is the black triangle over the anchor site `v - (phi(v), phi(v))`.

* `interfaceAtom_anchor_footprint`: the quotient of that black triangle lies in the footprint of the
  expanded pattern of the atom;
* `interfaceGroup_anchor_footprint`: hence in the footprint of every regrouped group containing the
  atom, and the group meets the anchor site (`interfaceGroup_meets_anchor`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

section Vertical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- A square lies in the two-square neighbourhood of every set containing it. -/
theorem mem_nbhd2_self {D : Set Square} {x : Square} (hx : x ∈ D) : x ∈ nbhd2 D := by
  unfold nbhd2 sqStarDistToSet
  refine (sInf_le (Set.mem_image_of_mem (fun y => (sqStarDist x y : WithTop ℕ)) hx)).trans ?_
  have h0 : sqStarDist x x = 0 := by
    unfold sqStarDist
    exact SimpleGraph.dist_self
  rw [h0]
  exact_mod_cast Nat.zero_le 2

/-- The horizontal reference face over the column `v` of a graph configuration: the face between the
highest occupied cube `(v, h(v) - 1)` and the first empty one. -/
def interfaceHorizontalFace (σ : Cube → Bool) (v : ℤ × ℤ) : OrientedReferenceFace :=
  (((v.1, v.2, TiltedIsing.columnHeight σ v - 1), (2 : Fin 3)),
    σ (v.1, v.2, TiltedIsing.columnHeight σ v - 1))

/-- The horizontal face over a column of a graph reference is a reference face lying in the
footprint mask of every set of columns containing `v`. -/
theorem interfaceHorizontalFace_mem {σ : Cube → Bool} (hgraph : IsGraphConfiguration σ)
    (N : Set Square) (v : ℤ × ℤ) (hv : v ∈ N) :
    interfaceHorizontalFace σ v ∈ axisReferenceFootprint 2 σ N := by
  have h1 : σ (v.1, v.2, TiltedIsing.columnHeight σ v - 1) = true := by
    rw [hgraph v]; simp
  have h2 : σ (v.1, v.2, TiltedIsing.columnHeight σ v) = false := by
    rw [hgraph v]; simp
  refine ⟨⟨?_, rfl⟩, ?_, ?_⟩
  · change σ (v.1, v.2, TiltedIsing.columnHeight σ v - 1) ≠
      σ ((v.1, v.2, TiltedIsing.columnHeight σ v - 1) + TiltedIsing.unitVec 2)
    have e : ((v.1, v.2, TiltedIsing.columnHeight σ v - 1) : Cube) + TiltedIsing.unitVec 2 =
        (v.1, v.2, TiltedIsing.columnHeight σ v) := by
      ext <;> simp [TiltedIsing.unitVec]
    rw [e, h1, h2]
    decide
  · simpa [interfaceHorizontalFace, axisPlanePoint] using hv
  · have e : ((v.1, v.2, TiltedIsing.columnHeight σ v - 1) : Cube) + TiltedIsing.unitVec 2 =
        (v.1, v.2, TiltedIsing.columnHeight σ v) := by
      ext <;> simp [TiltedIsing.unitVec]
    simpa [interfaceHorizontalFace, axisPlanePoint, e] using hv

/-- The first triangle of the horizontal face over `v` is the black triangle over the anchor site. -/
theorem interfaceHorizontalFace_black (σ : Cube → Bool) (v : ℤ × ℤ) :
    (plaquetteEdge (interfaceHorizontalFace σ v).1.1 (interfaceHorizontalFace σ v).1.2).1 =
      blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight σ) v) := by
  simp only [interfaceHorizontalFace, plaquetteEdge, interfaceColumnAnchorSite, diagProj]
  congr 1
  ext <;> simp <;> ring

/-- **The anchor triangle of a column in the support of a vertical defect of an atom lies in the
footprint of the atom** (`z in D_delta` implies `q_z in F_delta`). -/
theorem interfaceAtom_anchor_footprint (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgraph : IsGraphConfiguration φ.1)
    (e : AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface)
    (he : e ∈ G.history.verticalDefects) (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support) :
    quotientHex (diagonalLattice n Θ₁ Θ₂)
        (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v)) ∈
      interfaceFaceFootprint (interfacePerturbedExpandedPattern G) := by
  have hq : interfaceHorizontalFace φ.1 v ∈
      interfaceBaseAssignedFootprint G.history.lower G.history.verticalDefects (Sum.inr ⟨e, he⟩) :=
    interfaceHorizontalFace_mem hgraph _ v (mem_nbhd2_self hv)
  have hq2 : interfaceHorizontalFace φ.1 v ∈
      (interfaceBaseFootprintComponents G.history.lower G.history.verticalDefects G.component).1 :=
    Set.mem_iUnion₂.mpr ⟨Sum.inr ⟨e, he⟩, G.everyMemberBelongs _, hq⟩
  have hq3 : interfaceHorizontalFace φ.1 v ∈ interfaceExpandedFootprint G.history G.component :=
    interfaceExpandedFootprint_old_subset G.history G.component hq2
  have hsub : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
      projectedFootprintTriangleSupport (interfaceExpandedFootprint G.history G.component) :=
    ⟨interfaceHorizontalFace φ.1 v, hq3, Or.inl (interfaceHorizontalFace_black φ.1 v).symm⟩
  have hq' : quotientHex (diagonalLattice n Θ₁ Θ₂)
      (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v)) ∈
      interfaceQuotientPatternTriangles
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceExpandedFootprint G.history G.component) := by
    rw [interfaceQuotientPatternTriangles_image_eq]
    exact ⟨_, hsub, rfl⟩
  have hc' : ((interfacePerturbedExpandedPattern G :
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
        Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint G.history G.component := by
    rw [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  rw [← hc'] at hq'
  have : quotientHex (diagonalLattice n Θ₁ Θ₂)
      (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v)) ∈
      (interfaceFaceFootprint (interfacePerturbedExpandedPattern G) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    rw [interfaceFaceFootprint_coe]
    exact hq'
  exact this

/-- The anchor triangle lies in the footprint of every regrouped group containing the atom. -/
theorem interfaceGroup_anchor_footprint
    {enl : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B)
    {g : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ))}
    {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ} (hG : G ∈ g.biUnion id)
    (hgraph : IsGraphConfiguration φ.1)
    (e : AxisTorusDefect n Θ₁ Θ₂ 2 G.history.lower.finalSurface)
    (he : e ∈ G.history.verticalDefects) (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support) :
    quotientHex (diagonalLattice n Θ₁ Θ₂)
        (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v)) ∈
      interfaceFaceFootprint (mixedFamilyPattern enl g) := by
  obtain ⟨B, hBg, hGB⟩ := Finset.mem_biUnion.mp hG
  exact interfaceFaceFootprint_mono
    (interfaceAtomPattern_subset_group (hcover B) hBg hGB)
    (interfaceAtom_anchor_footprint G hgraph e he v hv)

end Vertical

/-! ## Statement

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("`z in D_delta` implies `q_z in F_delta`"), §3.3.3 [`sec:interface-components`]
(the assigned footprint of a third-stage defect).  Lean: `interfaceAtom_anchor_footprint`,
`interfaceGroup_anchor_footprint`.  Quantifiers: all of `n Theta_1 Theta_2`, the reference `phi` with its
monotonicity, an atom `G`, a vertical defect `e` of `G`, a column `v`.  Premises: `IsGraphConfiguration phi`
(discharged for the reference of a physical tiling by `interfaceReferenceSurface_isGraph`), `v` in the support
lift of `e`; for the group version the enlargement `enl` covers the expanded patterns of its atoms
(`interfaceWitnessEnlargement_cover`).  Conclusion: the quotient of the black triangle over the anchor site
`v - (h(v), h(v))` lies in the footprint of the expanded pattern of the atom (of the group).  Constants:
none. -/

end

end TiltedIsing.Impl.Transfer

end
