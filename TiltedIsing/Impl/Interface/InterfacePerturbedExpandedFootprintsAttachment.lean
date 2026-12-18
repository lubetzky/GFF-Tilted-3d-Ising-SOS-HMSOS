-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsThirdStage
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryQuotientGas

/-! # Connected carriers for third-stage first exits

The no-bubble first-exit path is converted to a connected projected carrier, then attached to
the lower footprint through the boundary plaquette (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

/-- Cubes reachable from a root through star steps that remain inside `D`. -/
def interfaceStarReachableSet (D : Set Cube) (root : Cube) : Set Cube :=
  {c | Relation.ReflTransGen (fun x y => D x ∧ D y ∧ TiltedIsing.StarAdj x y) root c}

/-- The path carrier of a star-connected component is connected in the cube star graph. -/
theorem interfaceStarReachableSet_connected {D : Set Cube} {root : Cube} (hroot : D root) :
    (interfaceCubeStarGraph.induce (interfaceStarReachableSet D root)).Connected := by
  let K := interfaceStarReachableSet D root
  let R := fun x y => D x ∧ D y ∧ TiltedIsing.StarAdj x y
  have hpath : ∀ {x : Cube} (p : Relation.ReflTransGen R root x),
      (interfaceCubeStarGraph.induce K).Reachable
        ⟨root, Relation.ReflTransGen.refl⟩ ⟨x, p⟩ := by
    intro x p
    induction p with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y p hxy ih =>
        have hadj : (interfaceCubeStarGraph.induce K).Adj
            ⟨x, p⟩ ⟨y, Relation.ReflTransGen.tail p hxy⟩ := by
          change TiltedIsing.StarAdj x y
          exact hxy.2.2
        exact ih.trans hadj.reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root, Relation.ReflTransGen.refl⟩, ?_⟩
  rintro ⟨x, hx⟩
  exact hpath hx

/-- A union of two connected induced regions is connected when an edge or a common vertex
joins them. -/
theorem interfaceConnectedUnion_touch {V : Type*} (G : SimpleGraph V)
    (A B : Set V) (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (htouch : ∃ x ∈ A, ∃ y ∈ B, x = y ∨ G.Adj x y) :
    (G.induce (A ∪ B)).Connected := by
  classical
  obtain ⟨x, hxA, y, hyB, hxy⟩ := htouch
  let S := A ∪ B
  let inA : G.induce A →g G.induce S :=
    { toFun := fun z => ⟨z.1, Or.inl z.2⟩
      map_rel' := by intro u v huv; exact huv }
  let inB : G.induce B →g G.induce S :=
    { toFun := fun z => ⟨z.1, Or.inr z.2⟩
      map_rel' := by intro u v huv; exact huv }
  obtain ⟨root, hroot⟩ := hA.nonempty
  let rootS : ↥S := ⟨root, Or.inl hroot⟩
  have hbridge : (G.induce S).Reachable
      (inA ⟨x, hxA⟩) (inB ⟨y, hyB⟩) := by
    rcases hxy with heq | hadj
    · have heq' : inA ⟨x, hxA⟩ = inB ⟨y, hyB⟩ := by
        apply Subtype.ext
        exact heq
      rw [heq']
    · exact SimpleGraph.Adj.reachable (show (G.induce S).Adj
        (inA ⟨x, hxA⟩) (inB ⟨y, hyB⟩) from hadj)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨rootS, ?_⟩
  rintro ⟨z, hz⟩
  rcases hz with hzA | hzB
  · have hp := (hA.preconnected ⟨root, hroot⟩ ⟨z, hzA⟩).map inA
    convert hp using 1 <;> apply Subtype.ext <;> rfl
  · have hrootX := (hA.preconnected ⟨root, hroot⟩ ⟨x, hxA⟩).map inA
    have hxyPath := hrootX.trans hbridge
    have hyZ := (hB.preconnected ⟨y, hyB⟩ ⟨z, hzB⟩).map inB
    convert hxyPath.trans hyZ using 1 <;> apply Subtype.ext <;> rfl

/-- Attach a family of connected regions to a connected core when each member meets or is
adjacent to the core. -/
theorem interfaceConnectedCore_touchingFamily {V ι : Type*} (G : SimpleGraph V)
    (A : Set V) (hA : (G.induce A).Connected) (B : ι → Set V)
    (hB : ∀ i, (G.induce (B i)).Connected)
    (htouch : ∀ i, ∃ x ∈ A, ∃ y ∈ B i, x = y ∨ G.Adj x y) :
    (G.induce (A ∪ ⋃ i, B i)).Connected := by
  classical
  let S := A ∪ ⋃ i, B i
  let inA : G.induce A →g G.induce S :=
    { toFun := fun z => ⟨z.1, Or.inl z.2⟩
      map_rel' := by intro u v huv; exact huv }
  let inB (i : ι) : G.induce (B i) →g G.induce S :=
    { toFun := fun z => ⟨z.1, Or.inr (Set.mem_iUnion.mpr ⟨i, z.2⟩)⟩
      map_rel' := by intro u v huv; exact huv }
  obtain ⟨root, hroot⟩ := hA.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root, Or.inl hroot⟩, ?_⟩
  rintro ⟨z, hz⟩
  rcases hz with hzA | hzRest
  · exact (hA.preconnected ⟨root, hroot⟩ ⟨z, hzA⟩).map inA
  · obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzRest
    obtain ⟨x, hxA, y, hyB, hxy⟩ := htouch i
    have hrootX := (hA.preconnected ⟨root, hroot⟩ ⟨x, hxA⟩).map inA
    have hbridge : (G.induce S).Reachable
        (⟨x, Or.inl hxA⟩ : ↥S) ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨i, hyB⟩)⟩ := by
      rcases hxy with heq | hadj
      · have heq' : (⟨x, Or.inl hxA⟩ : ↥S) =
          ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨i, hyB⟩)⟩ := by
          apply Subtype.ext
          exact heq
        rw [heq']
      · exact SimpleGraph.Adj.reachable (show (G.induce S).Adj
          ⟨x, Or.inl hxA⟩ ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨i, hyB⟩)⟩ from hadj)
    have hrootY := hrootX.trans hbridge
    have hyZ := (hB i).preconnected ⟨y, hyB⟩ ⟨z, hzi⟩ |>.map (inB i)
    exact hrootY.trans hyZ

/-- Cubes of one sign that disagree with the sorted reference. -/
def interfaceThirdStageSignRegion (I S : Cube → Bool) (root : Cube) : Set Cube :=
  {c | I c = I root ∧ I c ≠ S c}

/-- Cubes reachable from one changed cube through same-sign third-stage disagreements. -/
def interfaceThirdStageSignReach (I S : Cube → Bool) (root : Cube) : Set Cube :=
  interfaceStarReachableSet (interfaceThirdStageSignRegion I S root) root

/-- The projected honeycomb carrier of one no-bubble sign component. -/
def interfaceThirdStageProjectedSignReach {n Θ₁ Θ₂ : ℕ+}
    (I S : Cube → Bool) (root : Cube) :
    Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  ⋃ c ∈ interfaceThirdStageSignReach I S root,
    interfaceCubeQuotientProjection c

theorem interfaceThirdStageProjectedSignReach_connected {n Θ₁ Θ₂ : ℕ+}
    {I S : Cube → Bool} {root : Cube} (hroot : I root ≠ S root) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceThirdStageProjectedSignReach (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) I S root)).Connected := by
  have hregion : root ∈ interfaceThirdStageSignRegion I S root := ⟨rfl, hroot⟩
  have hconnected := interfaceStarReachableSet_connected hregion
  simpa [interfaceThirdStageProjectedSignReach, interfaceThirdStageSignReach,
    interfaceCubeQuotientProjection] using
      interfaceCubeProjection_union_connected_of_starConnected
        (interfaceThirdStageSignReach I S root) hconnected

theorem interfaceThirdStageSignReach_subset
    {I S : Cube → Bool} {root c : Cube}
    (hroot : I root ≠ S root) (hc : c ∈ interfaceThirdStageSignReach I S root) :
    I c ≠ S c := by
  change Relation.ReflTransGen _ _ _ at hc
  induction hc with
  | refl => exact hroot
  | @tail a b hab hstep ih => exact hstep.2.1.2

theorem interfaceThirdStageSignReach_root
    {I S : Cube → Bool} {root : Cube} (hroot : I root ≠ S root) :
    root ∈ interfaceThirdStageSignReach I S root :=
  Relation.ReflTransGen.refl

/-- The plaquette projection is contained in the projection of either incident cube. -/
private theorem interfacePlaquetteProjection_subset_sourceCube (b : Bond) :
    projectedPlaquetteTriangles b ⊆ cubeProjectionTriangles b.1 := by
  intro v hv
  simp only [cubeProjectionTriangles, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨(b.2, true), ?_⟩
  simpa [cubeBoundaryBond] using hv

private theorem interfacePlaquetteProjection_subset_targetCube (b : Bond) :
    projectedPlaquetteTriangles b ⊆
      cubeProjectionTriangles (b.1 + TiltedIsing.unitVec b.2) := by
  intro v hv
  simp only [cubeProjectionTriangles, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨(b.2, false), ?_⟩
  have hb : cubeBoundaryBond (b.1 + TiltedIsing.unitVec b.2) (b.2, false) = b := by
    simp [cubeBoundaryBond]
  simpa [hb] using hv

/-- The exit face of a changed third-stage cube connects its projected sign carrier to the
connected lower footprint. A common oriented reference face is in the retained third-stage
footprint; otherwise an endpoint is already changed in the lower output. -/
theorem interfacePerturbedThirdStageSignReach_touchesLowerCore
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (c : Cube)
    (hchange : interfaceRestrictedInterface X (fun D => D = C) c ≠
      interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C) c) :
    let keep := fun D => D = C
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    let H := interfaceRestrictedIntermediate X.lower X.verticalDefects keep
    let S := interfaceRestrictedOutput X.lower X.verticalDefects keep
    let I := interfaceRestrictedInterface X keep
    let A := quotientHex (diagonalLattice n Θ₁ Θ₂) ''
      (projectedFootprintTriangleSupport P ∪ projectCubeSet {x | H x ≠ φ.1 x} ∪
        projectCubeSet {x | S x ≠ φ.1 x})
    ∃ x ∈ A,
      ∃ y ∈ interfaceThirdStageProjectedSignReach
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
          (interfaceRestrictedInterface X (fun D => D = C))
          (interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C)) c,
        x = y ∨ (honeycombTorus n Θ₁ Θ₂).Adj x y := by
  classical
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = C
  let S := interfaceRestrictedOutput X.lower X.verticalDefects keep
  let I := interfaceRestrictedInterface X keep
  let L := diagonalLattice n Θ₁ Θ₂
  let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
  let H := interfaceRestrictedIntermediate X.lower X.verticalDefects keep
  let A := quotientHex L ''
    (projectedFootprintTriangleSupport P ∪ projectCubeSet {x | H x ≠ φ.1 x} ∪
      projectCubeSet {x | S x ≠ φ.1 x})
  obtain ⟨Y, -, -, hfinal, -, hinterface, -, -⟩ :=
    interfaceComponents_independentDeletion X keep
  obtain ⟨M, hcfg, hNB⟩ := Y.interfaceAdmissible
  have hI : I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    simpa [I, hinterface] using hcfg
  have hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M I := by
    simpa [I, hinterface] using hNB
  have hTetris : tetris 2 I = S := by
    simpa [I, S, hinterface, hfinal] using Y.verticalTetris
  let F := interfaceComponents_rebasedRetainedVerticalFamily X keep
  have hF := interfaceComponents_rebasedRetainedVerticalFamily_separated X keep
  have hpatch := interfaceComponents_rebasedRetainedVerticalFamily_patch_eq X keep
  have hselectedAt (q : Cube) (hqchange : I q ≠ S q) :
      ∃ dSub : ↥X.verticalDefects,
        keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
          (Sum.inr dSub)) ∧
        axisPlanePoint 2 q ∈ axisSupportLift 2 dSub.1.support := by
    have hcombined : combineAxisDefectFamily n Θ₁ Θ₂ 2 S F hF q ≠ S q := by
      rw [hpatch]
      exact hqchange
    obtain ⟨d', hd', hdq⟩ := patch_changed_spin_member F hF q hcombined
    have hsupport : axisPlanePoint 2 q ∈ axisSupportLift 2 d'.support :=
      d'.supportLiftEq ▸ axisDefectSupport_of_spin_ne 2 d'.configuration S q hdq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd'
    have hrFilter := Finset.mem_filter.mp r.property
    have hdOrig : r.1 ∈ X.verticalDefects := hrFilter.1
    obtain ⟨hdWitness, hkeep⟩ := hrFilter.2
    let dSub : ↥X.verticalDefects := ⟨r.1, hdOrig⟩
    refine ⟨dSub, ?_, ?_⟩
    · simpa [dSub, keep] using hkeep
    · simpa [dSub, interfaceComponents_rebasedRetainedVerticalDefect_support] using hsupport
  rcases interfacePerturbedExpandedFootprint_signComponentExit hI hBubble hTetris c hchange with
    ⟨hcI, hcS, q, exit, hqI, hqS, hpath, hexit, hexitI, hexitS⟩ |
    ⟨hcI, hcS, q, exit, hqI, hqS, hpath, hexit, hexitI, hexitS⟩
  · have hqChange : I q ≠ S q := by rw [hqI, hqS]; decide
    obtain ⟨dSub, hselected, hqSupport⟩ := hselectedAt q hqChange
    have hqReach : q ∈ interfaceThirdStageSignReach I S c := by
      simpa [interfaceThirdStageSignReach, interfaceStarReachableSet,
        interfaceThirdStageSignRegion, hcI] using hpath
    have hSqExit : S q ≠ S exit := by rw [hqS, hexitS]; decide
    obtain ⟨b, hb, hbLeft, hbRight, u, huCube, v, hvFace, huv⟩ :=
      interfaceStarAdj_boundaryPlaquetteTouch hexit hSqExit
    have hfaceS : (b, S b.1) ∈ orientedReferenceFaces S := ⟨hb, rfl⟩
    by_cases hfaceφ : (b, S b.1) ∈ orientedReferenceFaces φ.1
    · have hsingle : ({squareOfCube q} : Set Square) ⊆ axisSupportLift 2 dSub.1.support := by
        rintro z hz
        rw [Set.mem_singleton_iff.mp hz]
        simpa [axisPlanePoint, squareOfCube] using hqSupport
      have hbLeftSupport : axisPlanePoint 2 b.1 ∈
          nbhd2 (axisSupportLift 2 dSub.1.support) :=
        nbhd2_mono_of_subset hsingle hbLeft
      have hbRightSupport : axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈
          nbhd2 (axisSupportLift 2 dSub.1.support) :=
        nbhd2_mono_of_subset hsingle hbRight
      have hassigned : (b, S b.1) ∈
          interfaceBaseAssignedFootprint X.lower X.verticalDefects (Sum.inr dSub) := by
        change (b, S b.1) ∈ axisReferenceFootprint 2 φ.1
          (nbhd2 (axisSupportLift 2 dSub.1.support))
        exact ⟨hfaceφ, hbLeftSupport, hbRightSupport⟩
      let owner := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inr dSub)
      have howner : Sum.inr dSub ∈ C.supp := by
        rw [← hselected]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff owner (Sum.inr dSub)).mpr rfl
      have hfaceP : (b, S b.1) ∈ P := by
        exact Set.mem_iUnion₂.mpr ⟨Sum.inr dSub, howner, hassigned⟩
      have hvP : v ∈ projectedFootprintTriangleSupport P := by
        refine ⟨(b, S b.1), hfaceP, ?_⟩
        simpa [projectedFootprintTriangleSupport, projectedPlaquetteTriangles] using hvFace
      have hA : quotientHex L v ∈ A := by
        refine ⟨v, ?_, rfl⟩
        exact Or.inl (Or.inl hvP)
      have hB : quotientHex L u ∈
          interfaceThirdStageProjectedSignReach I S c := by
        simp only [interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
          interfaceCubeQuotientProjection, Set.mem_image]
        exact ⟨q, hqReach, u, huCube, rfl⟩
      refine ⟨quotientHex L v, hA, quotientHex L u, hB, ?_⟩
      rcases huv with heq | hadj
      · exact Or.inl (congrArg (quotientHex L) heq.symm)
      · exact Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr
          ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)
    · have hendpoint : S b.1 ≠ φ.1 b.1 ∨
          S (b.1 + TiltedIsing.unitVec b.2) ≠
            φ.1 (b.1 + TiltedIsing.unitVec b.2) := by
        by_contra h
        have heq₀ : S b.1 = φ.1 b.1 := by
          by_contra hne
          exact h (Or.inl hne)
        have heq₁ : S (b.1 + TiltedIsing.unitVec b.2) =
            φ.1 (b.1 + TiltedIsing.unitVec b.2) := by
          by_contra hne
          exact h (Or.inr hne)
        have heq₀' : S (b, S b.1).1.1 = φ.1 (b, S b.1).1.1 := by
          simpa using heq₀
        have heq₁' : S ((b, S b.1).1.1 + TiltedIsing.unitVec (b, S b.1).1.2) =
            φ.1 ((b, S b.1).1.1 + TiltedIsing.unitVec (b, S b.1).1.2) := by
          simpa using heq₁
        exact hfaceφ ((orientedReferenceFaces_mem_congr S φ.1 (b, S b.1)
          heq₀' heq₁').mp hfaceS)
      have htarget : projectedPlaquetteTriangles b ⊆
          cubeProjectionTriangles (b.1 + TiltedIsing.unitVec b.2) :=
        interfacePlaquetteProjection_subset_targetCube b
      have hsource : projectedPlaquetteTriangles b ⊆ cubeProjectionTriangles b.1 :=
        interfacePlaquetteProjection_subset_sourceCube b
      rcases hendpoint with hleft | hright
      · have hvLower : v ∈ projectCubeSet {x | S x ≠ φ.1 x} :=
          ⟨b.1, hleft, hsource hvFace⟩
        have hA : quotientHex L v ∈ A := by
          refine ⟨v, ?_, rfl⟩
          exact Or.inr hvLower
        have hB : quotientHex L u ∈ interfaceThirdStageProjectedSignReach I S c := by
          simp only [interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
            interfaceCubeQuotientProjection, Set.mem_image]
          exact ⟨q, hqReach, u, huCube, rfl⟩
        refine ⟨quotientHex L v, hA, quotientHex L u, hB, ?_⟩
        rcases huv with heq | hadj
        · exact Or.inl (congrArg (quotientHex L) heq.symm)
        · exact Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr
            ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)
      · have hvLower : v ∈ projectCubeSet {x | S x ≠ φ.1 x} :=
          ⟨b.1 + TiltedIsing.unitVec b.2, hright, htarget hvFace⟩
        have hA : quotientHex L v ∈ A := by
          refine ⟨v, ?_, rfl⟩
          exact Or.inr hvLower
        have hB : quotientHex L u ∈ interfaceThirdStageProjectedSignReach I S c := by
          simp only [interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
            interfaceCubeQuotientProjection, Set.mem_image]
          exact ⟨q, hqReach, u, huCube, rfl⟩
        refine ⟨quotientHex L v, hA, quotientHex L u, hB, ?_⟩
        rcases huv with heq | hadj
        · exact Or.inl (congrArg (quotientHex L) heq.symm)
        · exact Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr
            ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)

  · have hqChange : I q ≠ S q := by rw [hqI, hqS]; decide
    obtain ⟨dSub, hselected, hqSupport⟩ := hselectedAt q hqChange
    have hqReach : q ∈ interfaceThirdStageSignReach I S c := by
      simpa [interfaceThirdStageSignReach, interfaceStarReachableSet,
        interfaceThirdStageSignRegion, hcI] using hpath
    have hSqExit : S q ≠ S exit := by rw [hqS, hexitS]; decide
    obtain ⟨b, hb, hbLeft, hbRight, u, huCube, v, hvFace, huv⟩ :=
      interfaceStarAdj_boundaryPlaquetteTouch hexit hSqExit
    have hfaceS : (b, S b.1) ∈ orientedReferenceFaces S := ⟨hb, rfl⟩
    by_cases hfaceφ : (b, S b.1) ∈ orientedReferenceFaces φ.1
    · have hsingle : ({squareOfCube q} : Set Square) ⊆ axisSupportLift 2 dSub.1.support := by
        rintro z hz
        rw [Set.mem_singleton_iff.mp hz]
        simpa [axisPlanePoint, squareOfCube] using hqSupport
      have hbLeftSupport : axisPlanePoint 2 b.1 ∈
          nbhd2 (axisSupportLift 2 dSub.1.support) :=
        nbhd2_mono_of_subset hsingle hbLeft
      have hbRightSupport : axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈
          nbhd2 (axisSupportLift 2 dSub.1.support) :=
        nbhd2_mono_of_subset hsingle hbRight
      have hassigned : (b, S b.1) ∈
          interfaceBaseAssignedFootprint X.lower X.verticalDefects (Sum.inr dSub) := by
        change (b, S b.1) ∈ axisReferenceFootprint 2 φ.1
          (nbhd2 (axisSupportLift 2 dSub.1.support))
        exact ⟨hfaceφ, hbLeftSupport, hbRightSupport⟩
      let owner := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inr dSub)
      have howner : Sum.inr dSub ∈ C.supp := by
        rw [← hselected]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff owner (Sum.inr dSub)).mpr rfl
      have hfaceP : (b, S b.1) ∈ P :=
        Set.mem_iUnion₂.mpr ⟨Sum.inr dSub, howner, hassigned⟩
      have hvP : v ∈ projectedFootprintTriangleSupport P := by
        refine ⟨(b, S b.1), hfaceP, ?_⟩
        simpa [projectedFootprintTriangleSupport, projectedPlaquetteTriangles] using hvFace
      have hA : quotientHex L v ∈ A := by
        refine ⟨v, ?_, rfl⟩
        exact Or.inl (Or.inl hvP)
      have hB : quotientHex L u ∈ interfaceThirdStageProjectedSignReach I S c := by
        simp only [interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
          interfaceCubeQuotientProjection, Set.mem_image]
        exact ⟨q, hqReach, u, huCube, rfl⟩
      refine ⟨quotientHex L v, hA, quotientHex L u, hB, ?_⟩
      rcases huv with heq | hadj
      · exact Or.inl (congrArg (quotientHex L) heq.symm)
      · exact Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr
          ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)
    · have hendpoint : S b.1 ≠ φ.1 b.1 ∨
          S (b.1 + TiltedIsing.unitVec b.2) ≠
            φ.1 (b.1 + TiltedIsing.unitVec b.2) := by
        by_contra h
        have heq₀ : S b.1 = φ.1 b.1 := by
          by_contra hne
          exact h (Or.inl hne)
        have heq₁ : S (b.1 + TiltedIsing.unitVec b.2) =
            φ.1 (b.1 + TiltedIsing.unitVec b.2) := by
          by_contra hne
          exact h (Or.inr hne)
        have heq₀' : S (b, S b.1).1.1 = φ.1 (b, S b.1).1.1 := by
          simpa using heq₀
        have heq₁' : S ((b, S b.1).1.1 + TiltedIsing.unitVec (b, S b.1).1.2) =
            φ.1 ((b, S b.1).1.1 + TiltedIsing.unitVec (b, S b.1).1.2) := by
          simpa using heq₁
        exact hfaceφ ((orientedReferenceFaces_mem_congr S φ.1 (b, S b.1)
          heq₀' heq₁').mp hfaceS)
      have htarget : projectedPlaquetteTriangles b ⊆
          cubeProjectionTriangles (b.1 + TiltedIsing.unitVec b.2) :=
        interfacePlaquetteProjection_subset_targetCube b
      have hsource : projectedPlaquetteTriangles b ⊆ cubeProjectionTriangles b.1 :=
        interfacePlaquetteProjection_subset_sourceCube b
      rcases hendpoint with hleft | hright
      · have hvLower : v ∈ projectCubeSet {x | S x ≠ φ.1 x} :=
          ⟨b.1, hleft, hsource hvFace⟩
        have hA : quotientHex L v ∈ A := by
          refine ⟨v, ?_, rfl⟩
          exact Or.inr hvLower
        have hB : quotientHex L u ∈ interfaceThirdStageProjectedSignReach I S c := by
          simp only [interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
            interfaceCubeQuotientProjection, Set.mem_image]
          exact ⟨q, hqReach, u, huCube, rfl⟩
        refine ⟨quotientHex L v, hA, quotientHex L u, hB, ?_⟩
        rcases huv with heq | hadj
        · exact Or.inl (congrArg (quotientHex L) heq.symm)
        · exact Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr
            ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)
      · have hvLower : v ∈ projectCubeSet {x | S x ≠ φ.1 x} :=
          ⟨b.1 + TiltedIsing.unitVec b.2, hright, htarget hvFace⟩
        have hA : quotientHex L v ∈ A := by
          refine ⟨v, ?_, rfl⟩
          exact Or.inr hvLower
        have hB : quotientHex L u ∈ interfaceThirdStageProjectedSignReach I S c := by
          simp only [interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
            interfaceCubeQuotientProjection, Set.mem_image]
          exact ⟨q, hqReach, u, huCube, rfl⟩
        refine ⟨quotientHex L v, hA, quotientHex L u, hB, ?_⟩
        rcases huv with heq | hadj
        · exact Or.inl (congrArg (quotientHex L) heq.symm)
        · exact Or.inr ((quotientHoneycomb_adj_iff L _ _).mpr
            ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)

/-- The old footprint and the projections of all three isolated changes form a connected
quotient triangle region. The third-stage changes are attached by their no-bubble first exits
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprintInput_connected
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) '' interfaceExpandedFootprintInput X C)).Connected := by
  classical
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = C
  let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
  let H := interfaceRestrictedIntermediate X.lower X.verticalDefects keep
  let S := interfaceRestrictedOutput X.lower X.verticalDefects keep
  let I := interfaceRestrictedInterface X keep
  let L := diagonalLattice n Θ₁ Θ₂
  let lowerInput := projectedFootprintTriangleSupport P ∪
    projectCubeSet {x | H x ≠ φ.1 x} ∪ projectCubeSet {x | S x ≠ φ.1 x}
  let A := quotientHex L '' lowerInput
  have hA : ((honeycombTorus n Θ₁ Θ₂).induce A).Connected := by
    simpa [A, lowerInput, P, H, S, keep] using
      interfaceExpandedFootprint_lowerChangesConnected X C
  let ι := {c : Cube // I c ≠ S c}
  let B : ι → Set (QuotientHexVertex L) := fun c =>
    interfaceThirdStageProjectedSignReach I S c.1
  have hB : ∀ c : ι, ((honeycombTorus n Θ₁ Θ₂).induce (B c)).Connected := by
    intro c
    exact interfaceThirdStageProjectedSignReach_connected c.property
  have htouch : ∀ c : ι, ∃ x ∈ A, ∃ y ∈ B c,
      x = y ∨ (honeycombTorus n Θ₁ Θ₂).Adj x y := by
    intro c
    simpa [A, lowerInput, P, H, S, I, keep, B] using
      interfacePerturbedThirdStageSignReach_touchesLowerCore X C c.1 c.property
  have hjoined := interfaceConnectedCore_touchingFamily
    (honeycombTorus n Θ₁ Θ₂) A hA B hB htouch
  have hfamily : (⋃ c : ι, B c) = quotientHex L ''
      projectCubeSet {x | I x ≠ S x} := by
    ext z
    constructor
    · intro hz
      obtain ⟨c, hcz⟩ := Set.mem_iUnion.mp hz
      simp only [B, interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
        interfaceCubeQuotientProjection, Set.mem_image] at hcz
      obtain ⟨x, hxreach, v, hvCube, hvz⟩ := hcz
      have hxchange := interfaceThirdStageSignReach_subset c.property hxreach
      exact ⟨v, ⟨x, hxchange, hvCube⟩, hvz⟩
    · intro hz
      simp only [Set.mem_image] at hz
      rcases hz with ⟨v, hv, rfl⟩
      rcases hv with ⟨x, hxchange, hvCube⟩
      let c : ι := ⟨x, hxchange⟩
      have hxreach : x ∈ interfaceThirdStageSignReach I S x :=
        interfaceThirdStageSignReach_root hxchange
      have hzB : quotientHex L v ∈ B c := by
        simp only [B, interfaceThirdStageProjectedSignReach, Set.mem_iUnion₂,
          interfaceCubeQuotientProjection, Set.mem_image]
        exact ⟨x, hxreach, v, hvCube, rfl⟩
      exact Set.mem_iUnion.mpr ⟨c, hzB⟩
  have hstageSet : {x | S x ≠ φ.1 x} ∪ {x | I x ≠ S x} =
      {x | I x ≠ φ.1 x} ∪ {x | S x ≠ φ.1 x} := by
    ext x
    cases hi : I x <;> cases hs : S x <;> cases hp : φ.1 x <;>
      simp [hi, hs, hp]
  have hprojectUnion (U V : Set Cube) : projectCubeSet (U ∪ V) =
      projectCubeSet U ∪ projectCubeSet V := by
    ext v
    simp [projectCubeSet, Set.mem_union, exists_or, or_and_right]
  have hstageProject : projectCubeSet {x | S x ≠ φ.1 x} ∪
      projectCubeSet {x | I x ≠ S x} =
      projectCubeSet {x | I x ≠ φ.1 x} ∪ projectCubeSet {x | S x ≠ φ.1 x} := by
    rw [← hprojectUnion, hstageSet, hprojectUnion]
  have htail : projectCubeSet {x | S x ≠ φ.1 x} ∪
      projectCubeSet {x | I x ≠ φ.1 x} =
      projectCubeSet {x | S x ≠ φ.1 x} ∪ projectCubeSet {x | I x ≠ S x} := by
    calc
      _ = projectCubeSet {x | I x ≠ φ.1 x} ∪
          projectCubeSet {x | S x ≠ φ.1 x} := Set.union_comm _ _
      _ = projectCubeSet {x | S x ≠ φ.1 x} ∪
          projectCubeSet {x | I x ≠ S x} := hstageProject.symm
  have hinputDef : interfaceExpandedFootprintInput X C =
      lowerInput ∪ projectCubeSet {x | I x ≠ S x} := by
    change (projectedFootprintTriangleSupport P ∪ projectCubeSet {x | H x ≠ φ.1 x} ∪
        projectCubeSet {x | S x ≠ φ.1 x} ∪ projectCubeSet {x | I x ≠ φ.1 x}) =
      (projectedFootprintTriangleSupport P ∪ projectCubeSet {x | H x ≠ φ.1 x} ∪
        projectCubeSet {x | S x ≠ φ.1 x}) ∪ projectCubeSet {x | I x ≠ S x}
    simp only [Set.union_assoc]
    exact congrArg (fun U => projectedFootprintTriangleSupport P ∪
      (projectCubeSet {x | H x ≠ φ.1 x} ∪ U)) htail
  have himage : quotientHex L '' interfaceExpandedFootprintInput X C =
      A ∪ ⋃ c : ι, B c := by
    rw [hinputDef, Set.image_union, ← hfamily]
  rw [himage]
  exact hjoined

/-- The quotient pattern of every isolated expanded footprint is connected after the reference
tiling closure (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_connected
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceQuotientPatternTriangles
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceExpandedFootprint X C))).Connected :=
  interfaceExpandedFootprint_connected_of_inputSupport X C
    (interfaceExpandedFootprintInput_connected X C)

/-- Formal statement bundle for `prop:interface-perturbed-expanded-footprints` (§3.3.6 [`sec:interface-perturbed-projected-history`]).
The first two clauses are the connectedness and three-excess footprint bound for each base
component; determination is extensional in the old footprint and its isolated stage data. The
remaining clauses are the source's overlap regrouping, positive family budget, changed-cube
ownership, adjacency separation, and unique changed-plaquette assignment. -/
def InterfacePerturbedExpandedFootprintsStatement : Prop :=
  (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
      (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (interfaceQuotientPatternTriangles
          (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
            interfaceExpandedFootprint X C))).Connected ∧
      (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceExpandedFootprint X C) \
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)).ncard : ℝ) ≤
        3 * (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2) ∧
  (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
      (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
      (D : (interfaceBaseOverlapGraph Y.lower Y.verticalDefects).ConnectedComponent),
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 =
        (interfaceBaseFootprintComponents Y.lower Y.verticalDefects D).1 →
      interfaceRestrictedIntermediate X.lower X.verticalDefects (fun E => E = C) =
        interfaceRestrictedIntermediate Y.lower Y.verticalDefects (fun E => E = D) →
      interfaceRestrictedOutput X.lower X.verticalDefects (fun E => E = C) =
        interfaceRestrictedOutput Y.lower Y.verticalDefects (fun E => E = D) →
      interfaceRestrictedInterface X (fun E => E = C) =
        interfaceRestrictedInterface Y (fun E => E = D) →
      interfaceExpandedFootprint X C = interfaceExpandedFootprint Y D) ∧
  ((∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ),
      (∀ A B : (interfaceExpandedOverlapGraph X).ConnectedComponent, A ≠ B →
        Disjoint (interfaceExpandedComponentUnion X A)
          (interfaceExpandedComponentUnion X B)) ∧
      (∀ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        InterfaceComponentsDeletionStatement X (fun C => C ∈ A.supp)) ∧
      (∀ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          H.excess = ∑ C ∈ interfaceExpandedGroupBaseFinset X A,
            (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2)) ∧
    InterfacePerturbedExpandedFootprintBudgetStatement) ∧
  (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
      (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
      (c : Cube),
      (interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c ∨
        interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c ∨
        interfaceRestrictedInterface X keep c ≠ φ.1 c) →
      ∃ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        interfaceExpandedGroupOwnsCube X A c) ∧
  (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
      (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
      (c d : Cube),
      (interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c ∨
        interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c ∨
        interfaceRestrictedInterface X keep c ≠ φ.1 c) →
      (interfaceRestrictedIntermediate X.lower X.verticalDefects keep d ≠ φ.1 d ∨
        interfaceRestrictedOutput X.lower X.verticalDefects keep d ≠ φ.1 d ∨
        interfaceRestrictedInterface X keep d ≠ φ.1 d) →
      interfaceCubeFaceAdjacent c d →
      ∃ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        interfaceExpandedGroupOwnsCube X A c ∧ interfaceExpandedGroupOwnsCube X A d) ∧
  (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
      (σ : Cube → Bool) (b : Bond),
      (σ = X.lower.intermediate ∨ σ = X.lower.finalSurface ∨ σ = X.interface) →
      IsReferencePlaquette σ b ≠ IsReferencePlaquette φ.1 b →
      ∃! A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        interfaceExpandedGroupOwnsChangedPlaquette X σ b A)

/-- `prop:interface-perturbed-expanded-footprints`, assembled from its proved connectedness,
size, determination, regrouping, combination, and allocation steps (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem interfacePerturbedExpandedFootprints :
    InterfacePerturbedExpandedFootprintsStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Θ₁ Θ₂ φ hφ X C
    exact ⟨interfaceExpandedFootprint_connected X C,
      interfacePerturbedExpandedFootprint_projection_size_bound X C⟩
  · intro n Θ₁ Θ₂ φ hφ X Y C D hP hH hS hI
    exact interfacePerturbedExpandedFootprint_determinedByPattern X Y C D hP hH hS hI
  · exact interfacePerturbedExpandedFootprints_regroupIndependenceAndBudget
  · intro n Θ₁ Θ₂ φ hφ X keep c hchange
    exact interfacePerturbedExpandedFootprints_changedCubeHasExpandedOwner X keep c hchange
  · intro n Θ₁ Θ₂ φ hφ X keep c d hc hd hcd
    exact interfacePerturbedExpandedFootprints_faceAdjacentChangesShareOwner X keep c d hc hd hcd
  · intro n Θ₁ Θ₂ φ hφ X σ b hσ hchange
    exact interfacePerturbedExpandedFootprints_changedPlaquetteHasUniqueOwner X σ hσ b hchange

end TiltedIsing.Impl.Interface

end

/-!
## `prop:interface-perturbed-expanded-footprints`

```lean
theorem interfacePerturbedExpandedFootprints :
    InterfacePerturbedExpandedFootprintsStatement
```

* Source hypotheses: none; the statement quantifies over the actual complete histories, their
  prescribed periods and monotone reference, and their base components in the first two clauses.
* Each base component `C` (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]): the first clause quantifies over `X` and then
  `C`, and states connectedness of its quotient triangle pattern and the `3 E_C` excess bound.
* Given the periods, the defects of `C` and a pattern containing `P_C`, the expanded footprint can be
  tested and recovered: the second clause says equal old footprints and
  equal isolated intermediate, output and interface configurations give equal expanded patterns.
* Grouping by overlap of the expanded footprints gives the expanded components, which the paper
  says can be inserted and deleted independently, with additive excess. The third clause is a
  weaker Lean form, quantified over one expanded component `A` at a time: distinct components have
  disjoint unions; for each `A` some complete history retains exactly the base components of `A`,
  with the excess formula of `InterfaceComponentsDeletionStatement`; for each `A` some complete
  history has excess equal to the sum of the excesses `E_C` of the base components of `A`, an
  existence statement not tied to an insertion; and the compatible-family sum obeys the restricted
  positive budget. For a finite selection of expanded components, simultaneous deletion is
  `interfaceExpandedGroups_independentDeletion` and the corresponding excess statement is
  `interfaceExpandedGroups_independentInsertion` (`InterfacePerturbedExpandedFootprints`), which
  again asserts only the existence of a complete history with the summed excess.
* At each stage every changed cube projects into its component's footprint: the fourth clause assigns every changed
  cube to an expanded group whose quotient pattern contains all its projected triangles.
* Distinct expanded components change disjoint, nonadjacent sets of cubes: the fifth clause gives a common owner
  for any face-adjacent changed pair.
* Each changed plaquette belongs to exactly one expanded component: the final clause is the
  unique-owner statement for every plaquette whose disagreement status changes at a stage.
-/
