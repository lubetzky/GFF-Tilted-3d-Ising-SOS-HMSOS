-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ReferenceOrbitIncidence
public import TiltedIsing.Impl.Interface.ExpandedFootprintCoverage

/-! # Counting reference tiles added by tiling closure

See the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]: every added reference lozenge contains an outside
triangle, and different lozenges have different witnesses. Counts use
the physical face orbits and diagonal triangle orbits.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- The triangle support of an orbit pattern is exactly the union of the
actual two-triangle incidences of its physical faces. -/
theorem mem_interfaceQuotientPatternTriangles_iff
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ interfaceQuotientPatternTriangles W ↔
      ∃ q ∈ W, v ∈ interfaceQuotientPlaquetteTriangles q.1 := by
  constructor
  · rintro ⟨u,⟨q,hq,hu⟩,rfl⟩
    refine ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,hq,?_⟩
    apply quotientHex_mem_interfaceQuotientPlaquetteTriangles q.1 u
    simpa [projectedPlaquetteTriangles] using hu
  · rintro ⟨q,hq,hv⟩
    obtain ⟨c,hc⟩ := QuotientAddGroup.mk_surjective q.1.1
    let r : OrientedReferenceFace := ((c,q.1.2),q.2)
    have hr : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q := by
      exact Prod.ext (Prod.ext hc rfl) rfl
    have hv' : v ∈ quotientPlaquetteTriangles r.1 := by
      rw [← hr] at hv
      exact (interfaceQuotientPlaquetteTriangles_mk r.1) ▸ hv
    have hv'' : v = quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c q.1.2).1 ∨
        v = quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c q.1.2).2 := by
      simpa [r,quotientPlaquetteTriangles] using hv'
    rcases hv'' with rfl | rfl
    all_goals
      refine ⟨_,⟨r,?_,?_⟩,rfl⟩
      · change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈ W
        rwa [hr]
      · first | exact Or.inl rfl | exact Or.inr rfl

/-- The exact counting step from outside triangles to added reference
lozenges, the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. No geometric or excess bound is assumed. -/
theorem interfaceReferenceTilingClosure_added_ncard_le
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (href : IsMonotoneSurface φ.1)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) (S : Set HexVertex) :
    ((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceReferenceTilingClosure φ.1 S) \ W).ncard ≤
    ((quotientHex (diagonalLattice n Θ₁ Θ₂) '' S) \
      interfaceQuotientPatternTriangles W).ncard := by
  let f := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
  let A := (f '' interfaceReferenceTilingClosure φ.1 S) \ W
  let B := (quotientHex (diagonalLattice n Θ₁ Θ₂) '' S) \
    interfaceQuotientPatternTriangles W
  have hA (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
      (hq : q ∈ A) : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    obtain ⟨r,hr,he⟩ := hq.1
    exact ⟨r,hr.1,he⟩
  have hw (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) (hq : q ∈ A) :
      ∃ v ∈ B, v ∈ interfaceQuotientPlaquetteTriangles q.1 := by
    obtain ⟨r,⟨hr,u,hur,huS⟩,rfl⟩ := hq.1
    have hu := quotientHex_mem_interfaceQuotientPlaquetteTriangles
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) r.1 u hur
    refine ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) u, ⟨⟨u,huS,rfl⟩,?_⟩,hu⟩
    intro hbad
    obtain ⟨p,hp,hup⟩ := (mem_interfaceQuotientPatternTriangles_iff W _).mp hbad
    have he := referenceFaceOrbit_eq_of_incidence φ href (f r) p
      ⟨r,hr,rfl⟩ (hW hp) _ hu hup
    exact hq.2 (he.symm ▸ hp)
  let chooseTriangle (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
    if hq : q ∈ A then (hw q hq).choose
    else quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex (0,0))
  have hm (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) (hq : q ∈ A) :
      chooseTriangle q ∈ B ∧
        chooseTriangle q ∈ interfaceQuotientPlaquetteTriangles q.1 := by
    simpa only [chooseTriangle, dif_pos hq] using (hw q hq).choose_spec
  exact Set.ncard_le_ncard_of_injOn chooseTriangle (fun q hq => (hm q hq).1)
    (fun q hq r hr he => referenceFaceOrbit_eq_of_incidence φ href q r
      (hA q hq) (hA r hr) (chooseTriangle q) (hm q hq).2 (he ▸ (hm r hr).2))

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The three-stage `3 E` bound, now after the actual reference tiling
closure, for a complete admissible history. To apply it to the source's
isolated component still requires independent deletion and the 
identity between isolated excess and the retained per-defect sum. -/
theorem interfaceHistory_threeStageClosureBound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) (hW : X.FootprintsIn W) :
    (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceReferenceTilingClosure φ.1
        (projectedFootprintTriangleSupport
          (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ⁻¹' W) ∪
          projectCubeSet {c | X.lower.intermediate c ≠ φ.1 c} ∪
          projectCubeSet {c | X.lower.finalSurface c ≠ φ.1 c} ∪
          projectCubeSet {c | X.interface c ≠ φ.1 c})) \ W).ncard : ℝ) ≤ 3 * X.excess := by
  have hc := interfaceReferenceTilingClosure_added_ncard_le φ hφ W hWφ
    (projectedFootprintTriangleSupport
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ⁻¹' W) ∪
      projectCubeSet {c | X.lower.intermediate c ≠ φ.1 c} ∪
      projectCubeSet {c | X.lower.finalSurface c ≠ φ.1 c} ∪
      projectCubeSet {c | X.interface c ≠ φ.1 c})
  have he : ((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
      (projectedFootprintTriangleSupport
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ⁻¹' W) ∪
        projectCubeSet {c | X.lower.intermediate c ≠ φ.1 c} ∪
        projectCubeSet {c | X.lower.finalSurface c ≠ φ.1 c} ∪
        projectCubeSet {c | X.interface c ≠ φ.1 c})) \
        interfaceQuotientPatternTriangles W) =
      (((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | X.lower.intermediate c ≠ φ.1 c}) ∪
        (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | X.lower.finalSurface c ≠ φ.1 c}) ∪
        (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | X.interface c ≠ φ.1 c})) \
        interfaceQuotientPatternTriangles W) := by
    simp only [Set.image_union, interfaceQuotientPatternTriangles]
    ext v
    simp only [Set.mem_diff, Set.mem_union]
    tauto
  rw [he] at hc
  exact (Nat.cast_le.mpr hc).trans (interfaceHistory_threeStageProjectionBound X W hW)

end
end TiltedIsing.Impl.Interface

/-!
## Helper `interfaceReferenceTilingClosure_added_ncard_le`

```lean
theorem interfaceReferenceTilingClosure_added_ncard_le
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (href : IsMonotoneSurface φ.1)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) (S : Set HexVertex) :
    ((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceReferenceTilingClosure φ.1 S) \ W).ncard ≤
    ((quotientHex (diagonalLattice n Θ₁ Θ₂) '' S) \
      interfaceQuotientPatternTriangles W).ncard
```

* Actual monotone physical reference: `φ href` with implicit prescribed periods.
* Old reference pattern: `W hW`; every face orbit of W is an actual reference face orbit.
* Arbitrary planar triangle set to close: `S`.
* Added reference lozenge orbits: the image of the actual `interfaceReferenceTilingClosure`, minus W.
* Outside triangle orbits: the image of S minus the actual `interfaceQuotientPatternTriangles W`.
* Conclusion: added-lozenge ncard is at most outside-triangle ncard. No excess estimate is a premise.
-/

/-!
## Helper `interfaceHistory_threeStageClosureBound`

```lean
theorem interfaceHistory_threeStageClosureBound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) (hW : X.FootprintsIn W) :
    (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceReferenceTilingClosure φ.1
        (projectedFootprintTriangleSupport
          (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ⁻¹' W) ∪
          projectCubeSet {c | X.lower.intermediate c ≠ φ.1 c} ∪
          projectCubeSet {c | X.lower.finalSurface c ≠ φ.1 c} ∪
          projectCubeSet {c | X.interface c ≠ φ.1 c})) \ W).ncard : ℝ) ≤ 3 * X.excess
```

* Complete actual three-stage admissible history: `X`, with implicit periods and monotone reference.
* Old patch: `W`; its reference membership is `hWφ`, and `hW` places actual base footprints in W.
* Region: old triangle support together with all three actual changed-cube projections.
* Closure: the existing physical reference tiling closure, counted after passage to actual face orbits.
* Conclusion: at most `3 * X.excess` newly added reference lozenges.
* Scope: complete-history estimate, not the isolated-component source node. It uses no allocated-excess identity as a premise.
-/
