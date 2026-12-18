-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsThirdStage
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
import TiltedIsing.Impl.Interface.GraphSurfaceFootprint
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Interface.InterfaceCopyBubbleFree
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryThirdAttachment
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Tetris.FirstExit

/-! # First-exit cubes in a common lift of an auxiliary history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def faceStep (c d : Cube) (i : Fin 3) (si : Bool) : Prop :=
  if si then d = c + TiltedIsing.unitVec i else c = d + TiltedIsing.unitVec i

private theorem faceAdjacent_step {c d : Cube}
    (h : interfaceCubeFaceAdjacent c d) :
    ∃ i : Fin 3, ∃ si : Bool, faceStep c d i si := by
  obtain ⟨i, hd | hc⟩ := h
  · exact ⟨i, true, by simpa [faceStep] using hd⟩
  · exact ⟨i, false, by simpa [faceStep] using hc⟩

private theorem faceStep_bond {c d : Cube} {i : Fin 3} {si : Bool}
    (h : faceStep c d i si) :
    cubeBoundaryBond c (i, si) = cubeBoundaryBond d (i, !si) := by
  cases si
  · change c = d + TiltedIsing.unitVec i at h
    subst c
    simp [cubeBoundaryBond, TiltedIsing.unitVec]
  · change d = c + TiltedIsing.unitVec i at h
    subst d
    simp [cubeBoundaryBond, TiltedIsing.unitVec]

private theorem faceStep_changedBond {c d : Cube} {i : Fin 3} {si : Bool}
    (S : Cube → Bool) (h : faceStep c d i si) (hspin : S c ≠ S d) :
    IsReferencePlaquette S (cubeBoundaryBond c (i, si)) := by
  cases si
  · change c = d + TiltedIsing.unitVec i at h
    subst c
    simpa [IsReferencePlaquette, cubeBoundaryBond, TiltedIsing.unitVec] using hspin.symm
  · change d = c + TiltedIsing.unitVec i at h
    subst d
    simpa [IsReferencePlaquette, cubeBoundaryBond, TiltedIsing.unitVec] using hspin

private theorem twoFaceStep_axes_ne {c m d : Cube} {i j : Fin 3}
    {si sj : Bool} (hstar : TiltedIsing.StarAdj c d)
    (hcm : faceStep c m i si)
    (hmd : faceStep m d j sj) : i ≠ j := by
  rcases c with ⟨cx, cy, cz⟩
  rcases m with ⟨mx, my, mz⟩
  rcases d with ⟨dx, dy, dz⟩
  change (cx, cy, cz) ≠ (dx, dy, dz) ∧
    (cx - dx) ^ 2 + (cy - dy) ^ 2 + (cz - dz) ^ 2 ≤ 2 at hstar
  intro hij
  subst j
  cases si <;> cases sj
  · fin_cases i <;> simp [faceStep, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals simp_all [Prod.mk.injEq]; nlinarith [hstar.2]
  · fin_cases i <;> simp [faceStep, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals exact False.elim (hstar.1 (by ext <;> simp_all))
  · fin_cases i <;> simp [faceStep, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals exact False.elim (hstar.1 (by ext <;> simp_all))
  · fin_cases i <;> simp [faceStep, TiltedIsing.unitVec,
      Prod.add_def] at hcm hmd
    all_goals simp_all [Prod.mk.injEq]; nlinarith [hstar.2]

private theorem faceAdjacent_starAdj {c d : Cube} (h : interfaceCubeFaceAdjacent c d) :
    TiltedIsing.StarAdj c d := by
  obtain ⟨i, hi | hi⟩ := h
  · subst d
    fin_cases i <;> norm_num [TiltedIsing.StarAdj, TiltedIsing.unitVec]
  · subst c
    fin_cases i <;> norm_num [TiltedIsing.StarAdj, TiltedIsing.unitVec]

private theorem axisPlanePoint_mem_nbhd2_of_starAdj {c d : Cube}
    (h : TiltedIsing.StarAdj c d) : axisPlanePoint 2 d ∈ nbhd2 {squareOfCube c} := by
  change squareOfCube d ∈ nbhd2 {squareOfCube c}
  apply mem_nbhd2_of_sqStarDist_le (a := squareOfCube c) (by simp)
  rw [sqStarDist_eq_supDist]
  have h' : interfaceCubeStarGraph.Adj c d := h
  rcases starAdj_squareProjection (interfaceCubeStarGraph.adj_symm h') with he | he
  · simp [he]
  · rw [he.2]
    decide

private theorem faceStep_columns {m y : Cube} {i : Fin 3} {positive : Bool} {D : Set Square}
    (hmy : faceStep m y i positive)
    (hm : axisPlanePoint 2 m ∈ D) (hy : axisPlanePoint 2 y ∈ D) :
    let b := cubeBoundaryBond m (i, positive)
    axisPlanePoint 2 b.1 ∈ D ∧ axisPlanePoint 2 (b.1 + TiltedIsing.unitVec b.2) ∈ D := by
  dsimp only
  cases positive
  · change m = y + TiltedIsing.unitVec i at hmy
    subst m
    simpa [cubeBoundaryBond] using And.intro hy hm
  · change y = m + TiltedIsing.unitVec i at hmy
    subst y
    exact ⟨hm, hy⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- A same-sign first exit from an actual third-stage change can be chosen
to meet the common lift. For an edge step, either its middle cube is itself
an exit, a changed middle cube anchors the far end, or the lower graph's
second face on the route anchors the far end (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdExit_meets_lift
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    {c y : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hchange : B.val.history.interface c ≠ B.val.history.lower.finalSurface c)
    (hcy : TiltedIsing.StarAdj c y)
    (hsign : B.val.history.interface y = B.val.history.interface c)
    (heq : B.val.history.interface y = B.val.history.lower.finalSurface y) :
    ∃ e, TiltedIsing.StarAdj c e ∧ MeetsW (P.liftComponent root) e ∧
      B.val.history.interface e = B.val.history.interface c ∧
      B.val.history.interface e = B.val.history.lower.finalSurface e := by
  let H := B.val.history
  let I := H.interface
  let S := H.lower.finalSurface
  let W := P.liftComponent root
  rcases interfaceStarAdj_facePath hcy with hface | ⟨m, hcm, hmy⟩
  · exact ⟨y, hcy, auxiliaryFaceNeighbor_meets hc hface, hsign, heq⟩
  have hm := auxiliaryFaceNeighbor_meets hc hcm
  by_cases hms : I m ≠ S m
  · have hfull : IsWCube W m := by
      have htri (k : Fin 6) : hexTri m k ∈ P.liftSupport := by
        have hproj := hexTri_mem_projection m k
        change quotientHex Λ (hexTri m k) ∈ P.support
        apply hW
        by_cases hr : I m = auxiliaryReference S₀ m
        · exact auxiliaryNormalizedBlock_stageChange_in_window U s B S (Or.inr (Or.inl rfl)) m
            (fun he => hms (hr.trans he.symm)) hproj
        · exact auxiliaryNormalizedBlock_stageChange_in_window U s B I (Or.inr (Or.inr rfl)) m
            hr hproj
      obtain ⟨k, hk⟩ := hm
      exact hexTri_all_mem_of_one (fun _ _ hv hw h => liftComponent_closed P root hv hw h)
        m htri hk
    exact ⟨y, hcy, auxiliaryFaceNeighbor_meets hfull hmy, hsign, heq⟩
  by_cases hmSign : I m = I c
  · exact ⟨m, faceAdjacent_starAdj hcm, hm, hmSign, not_ne_iff.mp hms⟩
  have hmySpin : S m ≠ S y := fun h => hmSign
    ((not_ne_iff.mp hms).trans (h.trans (heq.symm.trans hsign)))
  obtain ⟨i, si, hi⟩ := faceAdjacent_step hcm
  obtain ⟨j, sj, hj⟩ := faceAdjacent_step hmy
  let b := cubeBoundaryBond m (j, sj)
  have hb := faceStep_changedBond S hj hmySpin
  have hcols := faceStep_columns hj
    (axisPlanePoint_mem_nbhd2_of_starAdj (faceAdjacent_starAdj hcm))
    (axisPlanePoint_mem_nbhd2_of_starAdj hcy)
  obtain ⟨u, hu, v, hv, huv⟩ :=
    interfaceAdjacentCubeFaces_cross m i j (twoFaceStep_axes_ne hcy hi hj) (!si) sj
  rw [← faceStep_bond hi] at hu
  have huC : u ∈ cubeProjectionTriangles c :=
    Finset.mem_biUnion.mpr ⟨(i, si), Finset.mem_univ _, hu⟩
  obtain ⟨k, hk⟩ := cubeProjection_mem_hexTri huC
  have huW : u ∈ W := hk.symm ▸ hc k
  have hvS : v ∈ P.liftSupport := hW
    (auxiliaryNormalizedBlock_verticalCollarFace_in_window U s B c hchange b hb hcols.1 hcols.2 hv)
  have hvW := liftComponent_closed P root huW hvS huv
  rw [faceStep_bond hj] at hv
  obtain ⟨l, hl⟩ := cubeProjection_mem_hexTri
    (Finset.mem_biUnion.mpr ⟨(j, !sj), Finset.mem_univ _, hv⟩ : v ∈ cubeProjectionTriangles y)
  exact ⟨y, hcy, ⟨l, hl ▸ hvW⟩, hsign, heq⟩

/-- A supported plaquette meets the lift component in both triangles if it meets it in one. -/
theorem projectedFace_in_lift_of_one {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport) (b : Bond)
    (hs : ∀ v ∈ projectedPlaquetteTriangles b, v ∈ P.liftSupport)
    {u : HexVertex} (hu : u ∈ projectedPlaquetteTriangles b) (hW : u ∈ P.liftComponent root) :
    ∀ v ∈ projectedPlaquetteTriangles b, v ∈ P.liftComponent root := by
  intro v hv
  rcases (mem_projectedPlaquetteTriangles_iff b u).mp hu with rfl | rfl <;>
    rcases (mem_projectedPlaquetteTriangles_iff b v).mp hv with rfl | rfl
  · exact hW
  · exact liftComponent_closed P root hW (hs _ hv) (plaquetteEdge_adj b.1 b.2)
  · exact liftComponent_closed P root hW (hs _ hv) (plaquetteEdge_adj b.1 b.2).symm
  · exact hW

/-- A face path whose projections stay in the pattern stays in a single lifted component. -/
theorem facePath_in_lift_of_supported {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport)
    {Q : Set OrientedReferenceFace} {f g : OrientedReferenceFace}
    (supported : ∀ a ∈ Q, ∀ v ∈ projectedPlaquetteTriangles a.1, v ∈ P.liftSupport)
    (hp : PatchFaceReach Q f g)
    (hf : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) :
    ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ P.liftComponent root := by
  have carry {a b : ↥Q} (w : (physicalFaceGraph.induce Q).Walk a b)
      (ha : ∀ v ∈ projectedPlaquetteTriangles a.val.1, v ∈ P.liftComponent root) :
      ∀ v ∈ projectedPlaquetteTriangles b.val.1, v ∈ P.liftComponent root := by
    induction w with
    | nil => exact ha
    | @cons a b d hab _ ih =>
      apply ih
      obtain ⟨u, hu, v, hv, huv⟩ :=
        plaquetteAdj_projection_touch (show TiltedIsing.PlaquetteAdj a.val.1 b.val.1 from hab)
      have hvW : v ∈ P.liftComponent root := huv.elim (fun he => he ▸ ha u hu)
        (fun he => liftComponent_closed P root (ha u hu) (supported _ b.property v hv) he)
      exact projectedFace_in_lift_of_one P root b.val.1 (supported _ b.property) hv hvW
  obtain ⟨hfQ, hgQ, ⟨w⟩⟩ := hp
  exact carry (a := ⟨f, hfQ⟩) (b := ⟨g, hgQ⟩) w hf

private theorem singletonColPath {z : Cube} {r : Square} (hr : r ∈ nbhd2 {squareOfCube z}) :
    Relation.ReflTransGen
      (fun a b => a ∈ nbhd2 {squareOfCube z} ∧ b ∈ nbhd2 {squareOfCube z} ∧ SqAdj a b)
      r (squareOfCube z) := by
  obtain ⟨r', hr', hdist⟩ := mem_nbhd2_exists hr
  have he : r' = squareOfCube z := Set.mem_singleton_iff.mp hr'
  rw [he] at hdist
  exact nbhd2_path_to_center (D := {squareOfCube z}) (by simp) hdist

private theorem collar_in_lift_of_face
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    {c : Cube} (hc : B.val.history.interface c ≠ B.val.history.lower.finalSurface c) :
    let S := B.val.history.lower.finalSurface
    let V := axisReferenceFootprint 2 S (nbhd2 {squareOfCube c})
    ∀ f ∈ V, (∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) →
      ∀ g ∈ V, ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ P.liftComponent root := by
  intro S V f hf hfW g hg
  let N := nbhd2 {squareOfCube c}
  let h (z : Square) := charge (axisDefectSupport.axisFiber 2 S z)
  have hgraph : AxisHeightGraph 2 S h := axisHeightGraph_of_antitone 2 S B.val.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr B.val.history.lower.finalPeriodic.2)
  have toDot (a : OrientedReferenceFace) (ha : a ∈ V) :
      PatchFaceReach V a (axisColumnDot 2 (squareOfCube c) (h (squareOfCube c))) :=
    (axisReferenceFootprint_faceToDot 2 S h hgraph N a ha).trans
      (axisReferenceFootprint_dotPath 2 S h hgraph N ha.2.1 (singletonColPath ha.2.1))
  refine facePath_in_lift_of_supported P root ?_ ((toDot f hf).trans (toDot g hg).symm) hfW
  intro q hq v hv
  exact hW (auxiliaryNormalizedBlock_verticalCollarFace_in_window U s B c hc q.1
    hq.1.1 hq.2.1 hq.2.2 hv)

private theorem collar_anchor_of_signExit
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    {c q y : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hchange : B.val.history.interface c ≠ B.val.history.lower.finalSurface c)
    (hq : q ∈ interfaceThirdStageSignReach B.val.history.interface B.val.history.lower.finalSurface c)
    (hqy : TiltedIsing.StarAdj q y)
    (hys : B.val.history.interface y = B.val.history.interface c)
    (hy : B.val.history.interface y = B.val.history.lower.finalSurface y) :
    ∀ f ∈ axisReferenceFootprint 2 B.val.history.lower.finalSurface (nbhd2 {squareOfCube q}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let I := B.val.history.interface
  let S := B.val.history.lower.finalSurface
  let W := P.liftComponent root
  have hqChange : I q ≠ S q := interfaceThirdStageSignReach_subset hchange hq
  have hqSign : I q = I c := by
    change Relation.ReflTransGen
      (fun u v => (I u = I c ∧ I u ≠ S u) ∧ (I v = I c ∧ I v ≠ S v) ∧ TiltedIsing.StarAdj u v) c q at hq
    cases hq with
    | refl => rfl
    | tail _ he => exact he.2.1.1
  have hqW := auxiliaryNormalizedBlock_thirdSignReach_in_lift U s B P root hW hc hq
  have hqyS : S q ≠ S y := fun he => hqChange (hqSign.trans (hys.symm.trans (hy.trans he.symm)))
  obtain ⟨b, hb, hb₀, hb₁, u, hu, v, hv, huv⟩ := interfaceStarAdj_boundaryPlaquetteTouch hqy hqyS
  let f : OrientedReferenceFace := (b, S b.1)
  have hf : f ∈ axisReferenceFootprint 2 S (nbhd2 {squareOfCube q}) := ⟨⟨hb, rfl⟩, hb₀, hb₁⟩
  have support (w : HexVertex) (hw : w ∈ projectedPlaquetteTriangles b) : w ∈ P.liftSupport :=
    hW (auxiliaryNormalizedBlock_verticalCollarFace_in_window U s B q hqChange b hb hb₀ hb₁ hw)
  obtain ⟨k, hk⟩ := cubeProjection_mem_hexTri hu
  have huW : u ∈ W := hk.symm ▸ hqW k
  have hvW : v ∈ W := huv.elim (fun he => he ▸ huW)
    (fun he => liftComponent_closed P root huW (support v hv) he)
  exact collar_in_lift_of_face U s B P root hW hqChange f hf
    (projectedFace_in_lift_of_one P root b support hv hvW)

/-- All sorted-graph faces in the two-square collar of an anchored third-stage
change lie in the same lift as that change. This includes the sorting dots
and the faces on the exterior column steps (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCollar_in_lift
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    {c : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hchange : B.val.history.interface c ≠ B.val.history.lower.finalSurface c) :
    let S := B.val.history.lower.finalSurface
    ∀ f ∈ axisReferenceFootprint 2 S (nbhd2 {squareOfCube c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  intro S
  let I := B.val.history.interface
  let h (z : Square) := charge (axisDefectSupport.axisFiber 2 S z)
  let N (z : Cube) := nbhd2 {squareOfCube z}
  let anchored (z : Cube) := ∀ f ∈ axisReferenceFootprint 2 S (N z),
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root
  have hg : AxisHeightGraph 2 S h := axisHeightGraph_of_antitone 2 S B.val.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr B.val.history.lower.finalPeriodic.2)
  have propagate (z : Cube) (hp : z ∈ interfaceThirdStageSignReach I S c) :
      anchored z → anchored c := by
    change Relation.ReflTransGen (fun u v => (I u = I c ∧ I u ≠ S u) ∧
      (I v = I c ∧ I v ≠ S v) ∧ TiltedIsing.StarAdj u v) c z at hp
    induction hp with
    | refl => exact id
    | @tail x z _ hxz ih =>
      intro hz
      have hzx : squareOfCube z ∈ N x := axisPlanePoint_mem_nbhd2_of_starAdj hxz.2.2
      have hzz : squareOfCube z ∈ N z := mem_nbhd2_of_sqStarDist_le (a := squareOfCube z)
        (by simp) (by simp [sqStarDist_eq_supDist])
      let f := axisColumnDot 2 (squareOfCube z) (h (squareOfCube z))
      have hf : f ∈ axisReferenceFootprint 2 S (N x) := axisColumnDot_mem 2 S h hg (N x) _ hzx
      have hfW := hz f (axisColumnDot_mem 2 S h hg (N z) _ hzz)
      exact ih (collar_in_lift_of_face U s B P root hW hxz.1.2 f hf hfW)
  obtain ⟨q, y, hp, hqy, hys, hy⟩ := auxiliaryHistory_thirdStage_signExit B.val c hchange
  exact propagate q hp (collar_anchor_of_signExit U s B P root hW hc hchange hp hqy hys hy)

/-- Every anchored third-stage change of the actual copied block has a
same-sign path to a cube that agrees with the copied lower graph. The path
retains the changed prefix and includes an anchored face-or-edge exit
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_firstExit
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylPeriodic (matchingPeriodHom N) S' ∧ CylPeriodic (matchingPeriodHom N) I' ∧
      AntitoneIn 2 S' ∧ (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      (∀ c, I' c ≠ S' c → ∃ e,
        Relation.ReflTransGen
          (fun x y => I' x = I' c ∧ I' y = I' c ∧ TiltedIsing.StarAdj x y) c e ∧
        I' e = S' e) := by
  intro a b W S I
  obtain ⟨S', I', hS', hI', hSorder, hcopy, hchanges, _, _⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy U s B P hP root hM hW N hN height
  refine ⟨S', I', hS', hI', hSorder, hcopy, hchanges, ?_⟩
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let G := matchingPeriodHom N
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have anchor (x : Cube) (h : MeetsW W x) :
      S' (x + (A - D)) = S x ∧ I' (x + (A - D)) = I x := by
    have hx : MeetsW W (x + A) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by rwa [hexTri_vertical _ _ hA]⟩
    have hp := hcopy (x + A) hx
    change S' (x + A - D) = S (x + A - A) ∧ I' (x + A - D) = I (x + A - A) at hp
    rw [add_sub_cancel_right] at hp
    simpa only [sub_eq_add_neg, add_assoc] using hp
  intro c hc
  have hc' : I' (c + D - D) ≠ S' (c + D - D) := by rwa [add_sub_cancel_right]
  obtain ⟨d, hd, hdiff⟩ := (hchanges (c + D)).mp hc'
  let x := c + D - G d - A
  let t := A - D + G d
  have hx : IsWCube W x := by
    intro k
    have he : x + A = c + D - G d := sub_add_cancel _ _
    rw [← hexTri_vertical x A hA, he]
    exact hd k
  have hshift : x + t = c := by dsimp [x, t]; abel
  have copied (y : Cube) (hy : MeetsW W y) : S' (y + t) = S y ∧ I' (y + t) = I y := by
    change S' (y + (A - D + G d)) = S y ∧ I' (y + (A - D + G d)) = I y
    rw [← add_assoc, hS', hI']
    exact anchor y hy
  obtain ⟨q, y, hq, hqy, hySign, hyEq⟩ := auxiliaryHistory_thirdStage_signExit B.val x hdiff
  have hreach (z : Cube) (hz : z ∈ interfaceThirdStageSignReach I S x) : IsWCube W z :=
    auxiliaryNormalizedBlock_thirdSignReach_in_lift U s B P root hW hx hz
  have hqChange := interfaceThirdStageSignReach_subset hdiff hq
  have hqSign : I q = I x := by
    change Relation.ReflTransGen (fun u v => (I u = I x ∧ I u ≠ S u) ∧
      (I v = I x ∧ I v ≠ S v) ∧ TiltedIsing.StarAdj u v) x q at hq
    cases hq with
    | refl => rfl
    | tail _ h => exact h.2.1.1
  obtain ⟨e, hqe, he, heSign, heEq⟩ :=
    auxiliaryNormalizedBlock_thirdExit_meets_lift U s B P root hW (hreach q hq)
      hqChange hqy (hySign.trans hqSign.symm) hyEq
  have hcSign : I' c = I x := by rw [← hshift]; exact (copied x ⟨0, hx 0⟩).2
  have copyPath (z : Cube) (hz : z ∈ interfaceThirdStageSignReach I S x) :
      Relation.ReflTransGen
        (fun u v => I' u = I' c ∧ I' v = I' c ∧ TiltedIsing.StarAdj u v) (x + t) (z + t) := by
    change Relation.ReflTransGen (fun u v => (I u = I x ∧ I u ≠ S u) ∧
      (I v = I x ∧ I v ≠ S v) ∧ TiltedIsing.StarAdj u v) x z at hz
    induction hz with
    | refl => exact .refl
    | @tail u v hu huv ih =>
      have huW := hreach u hu
      have hvW := hreach v (hu.tail huv)
      exact ih.tail ⟨(copied u ⟨0, huW 0⟩).2.trans (huv.1.1.trans hcSign.symm),
        (copied v ⟨0, hvW 0⟩).2.trans (huv.2.1.1.trans hcSign.symm),
        interface_starAdj_add u v t huv.2.2⟩
  have path := copyPath q hq
  rw [hshift] at path
  refine ⟨e + t, path.tail ⟨?_, ?_, interface_starAdj_add q e t hqe⟩, ?_⟩
  · exact (copied q ⟨0, hreach q hq 0⟩).2.trans (hqSign.trans hcSign.symm)
  · exact (copied e he).2.trans (heSign.trans (hqSign.trans hcSign.symm))
  · exact (copied e he).2.trans (heEq.trans (copied e he).1.symm)

end
end TiltedIsing.Impl.RG
