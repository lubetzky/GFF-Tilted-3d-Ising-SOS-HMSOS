-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCollars
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstComponent
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryThirdAttachment
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsThirdStage
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Diagonal anchoring in the revised auxiliary window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem changedCube_in_collar_lift
    {Λ : Type} [AddCommGroup Λ] (G : Λ →+ Cube) (i : Fin 3)
    (σ : Cube → Bool) (h : Square → ℤ) (hg : AxisHeightGraph i σ h)
    (D : Set (CylAxisSquareTorus G i)) (a : Square)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport)
    (hroot : ∀ f ∈ cylLiftFirstComponentFaces G i σ D a,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root)
    (c : Cube) (hc : axisPlanePoint i c ∈ cylLiftedSupportComponent G i D a)
    (support : ∀ j, hexTri c j ∈ P.liftSupport)
    (hlocal : ∀ r : P.liftSupport, IsWCube (P.liftComponent r) c →
      ∀ f ∈ axisReferenceFootprint i σ (nbhd2 {axisPlanePoint i c}),
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent r) :
    IsWCube (P.liftComponent root) c := by
  let croot : P.liftSupport := ⟨hexTri c 0, support 0⟩
  have hcRoot : IsWCube (P.liftComponent croot) c :=
    hexTri_all_mem_of_one (fun _ _ hv hu hadj => liftComponent_closed P croot hv hu hadj)
      c support ⟨support 0, .refl _⟩
  let z := axisPlanePoint i c
  let f := axisColumnDot i z (h z)
  have hd : sqStarDist z z ≤ 2 := by simp [sqStarDist_eq_supDist]
  have hf : f ∈ cylLiftFirstComponentFaces G i σ D a :=
    axisColumnDot_mem i σ h hg _ z (mem_nbhd2_of_sqStarDist_le hc hd)
  have hf' : f ∈ axisReferenceFootprint i σ (nbhd2 {z}) :=
    axisColumnDot_mem i σ h hg _ z (mem_nbhd2_of_sqStarDist_le (a := z) rfl hd)
  let v := (plaquetteEdge f.1.1 f.1.2).1
  have hv : v ∈ projectedPlaquetteTriangles f.1 :=
    (mem_projectedPlaquetteTriangles_iff f.1 v).mpr (Or.inl rfl)
  obtain ⟨_, hvR⟩ := hroot f hf v hv
  obtain ⟨_, hvC⟩ := hlocal croot hcRoot f hf' v hv
  intro j
  obtain ⟨hjS, hjC⟩ := hcRoot j
  exact ⟨hjS, hvR.trans (hvC.symm.trans hjC)⟩

private theorem lowerCollar_in_lift {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport)
    (i : Fin 3) {σ τ : Cube → Bool} {a b h : Square → ℤ}
    (hσ : AxisHeightGraph 2 σ a) (hτ : AxisHeightGraph 2 τ b) (hg : AxisHeightGraph i τ h)
    (hs : ∀ c, σ c ≠ τ c → ∀ j, hexTri c j ∈ P.liftSupport)
    (hw : ∀ c, σ c ≠ τ c → ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport)
    {c : Cube} (hc : IsWCube (P.liftComponent root) c) (hd : σ c ≠ τ c) :
    ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let W := P.liftComponent root
  let Z (x : Cube) := nbhd2 {axisPlanePoint i x}
  let F (x : Cube) := axisReferenceFootprint i τ (Z x)
  have transport (x : Cube) (hx : σ x ≠ τ x) {f g : OrientedReferenceFace}
      (hf : f ∈ F x) (hg' : g ∈ F x)
      (hfW : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
      ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ W := by
    have toCenter (w : Square) (hw : w ∈ Z x) :
        Relation.ReflTransGen
          (fun u v => u ∈ Z x ∧ v ∈ Z x ∧ SqAdj u v) w (axisPlanePoint i x) := by
      obtain ⟨w', hw', hd⟩ := mem_nbhd2_exists hw
      have he : w' = axisPlanePoint i x := Set.mem_singleton_iff.mp hw'
      rw [he] at hd
      exact nbhd2_path_to_center (D := {axisPlanePoint i x}) (by simp) hd
    have toDot (f : OrientedReferenceFace) (hf : f ∈ F x) :
        PatchFaceReach (F x) f (axisColumnDot i (axisPlanePoint i x) (h (axisPlanePoint i x))) :=
      (axisReferenceFootprint_faceToDot i τ h hg (Z x) f hf).trans
        (axisReferenceFootprint_dotPath i τ h hg (Z x) hf.2.1 (toCenter _ hf.2.1))
    exact facePath_in_lift_of_supported P root (hw x hx) ((toDot f hf).trans (toDot g hg').symm) hfW
  obtain ⟨x, hx, hxd, hreach, hpos⟩ := verticalDot_anchored P root hσ hτ hs hc hd
  let z := squareOfCube c
  let f := axisColumnDot 2 z (b z)
  have hstep : f.1.1 + TiltedIsing.unitVec f.1.2 = axisColumnCube 2 z (b z) := by
    change axisColumnCube 2 z (b z - 1) + TiltedIsing.unitVec 2 = _
    rw [← axisColumnCube_succ]
    congr 1
    omega
  change x = f.1.1 ∨ x = axisColumnCube 2 z (b z) at hpos
  rw [← hstep] at hpos
  have hfW : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W := by
    intro v hv
    rcases hpos with hpos | hpos
    · obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
      rw [hj, ← hpos]
      exact hx j
    · obtain ⟨j, hj⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
      rw [hj, ← hpos]
      exact hx j
  have self (y : Cube) : axisPlanePoint i y ∈ Z y :=
    mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i y) (by simp)
      (by simp [sqStarDist_eq_supDist])
  have near {y z : Cube} (hyz : interfaceCubeFaceAdjacent y z) : axisPlanePoint i z ∈ Z y := by
    obtain ⟨j, hj | hj⟩ := hyz
    · subst z
      exact (axisBondColumns_mem_nbhd2 i {axisPlanePoint i y} (y, j) (Or.inl (by simp))).2
    · subst y
      exact (axisBondColumns_mem_nbhd2 i {axisPlanePoint i (z + TiltedIsing.unitVec j)} (z, j)
        (Or.inr (by simp))).1
  have hf : f ∈ F x := by
    have hface := (axisColumnDot_mem 2 τ b hτ {z} z (by simp)).1
    have hcols := axisBondColumns_mem_nbhd2 i {axisPlanePoint i x} f.1 (hpos.imp
      (fun he => Set.mem_singleton_iff.mpr (congrArg (axisPlanePoint i) he.symm))
      (fun he => Set.mem_singleton_iff.mpr (congrArg (axisPlanePoint i) he.symm)))
    exact ⟨hface, hcols.1, hcols.2⟩
  let anchored (y : Cube) := ∀ f ∈ F y, ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W
  have back (y : Cube) (hy : Relation.ReflTransGen
      (fun y z => (σ y ≠ τ y) ∧ (σ z ≠ τ z) ∧ interfaceCubeFaceAdjacent y z) c y) :
      anchored y → anchored c := by
    induction hy with
    | refl => exact id
    | @tail y z _ hyz ih =>
      intro hz
      let dot := axisColumnDot i (axisPlanePoint i z) (h (axisPlanePoint i z))
      exact ih (fun g hg' => transport y hyz.1
        (axisColumnDot_mem i τ h hg (Z y) _ (near hyz.2.2)) hg'
        (hz dot (axisColumnDot_mem i τ h hg (Z z) _ (self z))))
  exact back x hreach (fun g hg' => transport x hxd hf hg' hfW)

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

private theorem singletonColPath {z : Cube} {r : Square} (hr : r ∈ nbhd2 {squareOfCube z}) :
    Relation.ReflTransGen
      (fun a b => a ∈ nbhd2 {squareOfCube z} ∧ b ∈ nbhd2 {squareOfCube z} ∧ SqAdj a b)
      r (squareOfCube z) := by
  obtain ⟨r', hr', hdist⟩ := mem_nbhd2_exists hr
  have he : r' = squareOfCube z := Set.mem_singleton_iff.mp hr'
  rw [he] at hdist
  exact nbhd2_path_to_center (D := {squareOfCube z}) (by simp) hdist

section Actual

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)
  {L : AddSubgroup HexCoord} (P : TorusPartialMatching L)
  (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)

include hW

local notation "H" => X.history.lower
local notation "R" => auxiliaryReference S₀
local notation "G" => auxiliaryPeriodMap S₀

private theorem outerSingleton_supported {c : Cube} (hc : (H).intermediate c ≠ R c)
    (f : OrientedReferenceFace) (hf : f ∈ axisReferenceFootprint 0 R (nbhd2 {axisPlanePoint 0 c})) :
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
  have hp : combineCylAxisDefectFamily G 0 R (H).outerDefects (H).outerSeparated c ≠ R c :=
    (H).intermediateIsPatch ▸ hc
  obtain ⟨d, hd, hdc⟩ := cyl_patch_changed_spin_support (H).outerDefects (H).outerSeparated c hp
  exact fun v hv => hW (auxiliaryLiftFirst_outerFace_in_window X ⟨d, hd⟩ f
    (Set.mem_iUnion₂.mpr ⟨_, hdc, cylLiftFirst_singletonFootprint_subset 0 R hdc hf⟩) hv)

private theorem innerSingleton_supported {c : Cube} (hc : (H).finalSurface c ≠ (H).intermediate c)
    (f : OrientedReferenceFace)
    (hf : f ∈ axisReferenceFootprint 1 (H).intermediate (nbhd2 {axisPlanePoint 1 c})) :
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
  have hp : combineCylAxisDefectFamily G 1 (H).intermediate (H).innerDefects (H).innerSeparated c ≠
      (H).intermediate c := (H).finalIsPatch ▸ hc
  obtain ⟨d, hd, hdc⟩ := cyl_patch_changed_spin_support (H).innerDefects (H).innerSeparated c hp
  exact fun v hv => hW (auxiliaryLiftFirst_innerFace_in_window X ⟨d, hd⟩ f
    (Set.mem_iUnion₂.mpr ⟨_, hdc, cylLiftFirst_singletonFootprint_subset 1 (H).intermediate hdc hf⟩) hv)

private theorem thirdSingleton_supported {c : Cube} (hc : X.history.interface c ≠ (H).finalSurface c)
    (f : OrientedReferenceFace)
    (hf : f ∈ axisReferenceFootprint 2 (H).finalSurface (nbhd2 {squareOfCube c})) :
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftSupport := by
  have hp : combineCylAxisDefectFamily G 2 (H).finalSurface X.history.verticalDefects
      X.history.verticalSeparated c ≠ (H).finalSurface c := X.history.interfaceIsPatch ▸ hc
  obtain ⟨d, hd, hdc⟩ :=
    cyl_patch_changed_spin_support X.history.verticalDefects X.history.verticalSeparated c hp
  exact fun v hv => hW (auxiliaryLiftFirst_thirdFace_in_window X ⟨d, hd⟩ f
    (Set.mem_iUnion₂.mpr ⟨_, hdc, cylLiftFirst_singletonFootprint_subset 2 (H).finalSurface hdc hf⟩) hv)

private theorem thirdSignReach_in_lift (root : P.liftSupport)
    {c d : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hd : d ∈ interfaceThirdStageSignReach X.history.interface X.history.lower.finalSurface c) :
    IsWCube (P.liftComponent root) d := by
  let I := X.history.interface
  let S := X.history.lower.finalSurface
  let W := P.liftComponent root
  have support (x : Cube) (hx : I x ≠ S x) (k : Fin 6) : hexTri x k ∈ P.liftSupport := by
    have hproj := hexTri_mem_projection x k
    apply hW
    by_cases h : I x = auxiliaryReference S₀ x
    · exact auxiliaryLiftFirst_stageChange_in_window X S (Or.inr (Or.inl rfl)) x
        (fun he => hx (h.trans he.symm)) hproj
    · exact auxiliaryLiftFirst_stageChange_in_window X I (Or.inr (Or.inr rfl)) x h hproj
  change Relation.ReflTransGen (fun x y =>
    interfaceThirdStageSignRegion I S c x ∧ interfaceThirdStageSignRegion I S c y ∧
      TiltedIsing.StarAdj x y) c d at hd
  induction hd with
  | refl => exact hc
  | @tail x y _ hxy ih =>
    have hy := support y hxy.2.1.2
    obtain ⟨u, hu, v, hv, huv⟩ := interfaceCubeProjection_supports_touch_of_starAdj hxy.2.2
    obtain ⟨i, rfl⟩ := cubeProjection_mem_hexTri hu
    obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    have hj : hexTri y j ∈ W := huv.elim (fun h => h ▸ ih i)
      (fun h => liftComponent_closed P root (ih i) (hy j) h)
    exact hexTri_all_mem_of_one (fun _ _ hv hw h => liftComponent_closed P root hv hw h) y hy hj

private theorem collar_in_lift_of_face
    (root : P.liftSupport)
    {c : Cube} (hc : X.history.interface c ≠ X.history.lower.finalSurface c) :
    let S := X.history.lower.finalSurface
    let V := axisReferenceFootprint 2 S (nbhd2 {squareOfCube c})
    ∀ f ∈ V, (∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) →
      ∀ g ∈ V, ∀ v ∈ projectedPlaquetteTriangles g.1, v ∈ P.liftComponent root := by
  intro S V f hf hfW g hg
  let N := nbhd2 {squareOfCube c}
  let h (z : Square) := charge (axisDefectSupport.axisFiber 2 S z)
  have hgraph : AxisHeightGraph 2 S h := axisHeightGraph_of_antitone 2 S X.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
  have toDot (a : OrientedReferenceFace) (ha : a ∈ V) :
      PatchFaceReach V a (axisColumnDot 2 (squareOfCube c) (h (squareOfCube c))) :=
    (axisReferenceFootprint_faceToDot 2 S h hgraph N a ha).trans
      (axisReferenceFootprint_dotPath 2 S h hgraph N ha.2.1 (singletonColPath ha.2.1))
  refine facePath_in_lift_of_supported P root ?_ ((toDot f hf).trans (toDot g hg).symm) hfW
  intro q hq v hv
  exact thirdSingleton_supported X P hW hc q hq v hv

private theorem collar_anchor_of_signExit
    (root : P.liftSupport)
    {c q y : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hchange : X.history.interface c ≠ X.history.lower.finalSurface c)
    (hq : q ∈ interfaceThirdStageSignReach X.history.interface X.history.lower.finalSurface c)
    (hqy : TiltedIsing.StarAdj q y)
    (hys : X.history.interface y = X.history.interface c)
    (hy : X.history.interface y = X.history.lower.finalSurface y) :
    ∀ f ∈ axisReferenceFootprint 2 X.history.lower.finalSurface (nbhd2 {squareOfCube q}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let I := X.history.interface
  let S := X.history.lower.finalSurface
  let W := P.liftComponent root
  have hqChange : I q ≠ S q := interfaceThirdStageSignReach_subset hchange hq
  have hqSign : I q = I c := by
    change Relation.ReflTransGen
      (fun u v => (I u = I c ∧ I u ≠ S u) ∧ (I v = I c ∧ I v ≠ S v) ∧ TiltedIsing.StarAdj u v) c q at hq
    cases hq with
    | refl => rfl
    | tail _ he => exact he.2.1.1
  have hqW := thirdSignReach_in_lift X P hW root hc hq
  have hqyS : S q ≠ S y := fun he => hqChange (hqSign.trans (hys.symm.trans (hy.trans he.symm)))
  obtain ⟨b, hb, hb₀, hb₁, u, hu, v, hv, huv⟩ := interfaceStarAdj_boundaryPlaquetteTouch hqy hqyS
  let f : OrientedReferenceFace := (b, S b.1)
  have hf : f ∈ axisReferenceFootprint 2 S (nbhd2 {squareOfCube q}) := ⟨⟨hb, rfl⟩, hb₀, hb₁⟩
  have support (w : HexVertex) (hw : w ∈ projectedPlaquetteTriangles b) : w ∈ P.liftSupport :=
    thirdSingleton_supported X P hW hqChange f hf w hw
  obtain ⟨k, hk⟩ := cubeProjection_mem_hexTri hu
  have huW : u ∈ W := hk.symm ▸ hqW k
  have hvW : v ∈ W := huv.elim (fun he => he ▸ huW)
    (fun he => liftComponent_closed P root huW (support v hv) he)
  exact collar_in_lift_of_face X P hW root hqChange f hf
    (projectedFace_in_lift_of_one P root b support hv hvW)

/-- All sorted-graph faces in the two-square collar of an anchored third-stage
change lie in the same lift as that change. This includes the sorting dots
and the faces on the exterior column steps (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
private theorem thirdStageCollar_in_lift
    (root : P.liftSupport)
    {c : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hchange : X.history.interface c ≠ X.history.lower.finalSurface c) :
    let S := X.history.lower.finalSurface
    ∀ f ∈ axisReferenceFootprint 2 S (nbhd2 {squareOfCube c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  intro S
  let I := X.history.interface
  let h (z : Square) := charge (axisDefectSupport.axisFiber 2 S z)
  let N (z : Cube) := nbhd2 {squareOfCube z}
  let anchored (z : Cube) := ∀ f ∈ axisReferenceFootprint 2 S (N z),
    ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root
  have hg : AxisHeightGraph 2 S h := axisHeightGraph_of_antitone 2 S X.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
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
      exact ih (collar_in_lift_of_face X P hW root hxz.1.2 f hf hfW)
  obtain ⟨q, y, hp, hqy, hys, hy⟩ := auxiliaryHistory_thirdStage_signExit X c hchange
  exact propagate q hp (collar_anchor_of_signExit X P hW root hc hchange hp hqy hys hy)

/-- The complete outer sorting collar of an anchored change lies in its
pattern lift. The vertical changed interval first reaches a reference
face, and the collar walls connect it to the outer sorting dot
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
private theorem outerCollar_in_lift
    (root : P.liftSupport) (h₃ : 0 < lozengeCount S₀.n S₀.Θ₁ S₀.Θ₂ S₀.matching 2)
    {c : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hd : X.history.lower.intermediate c ≠ auxiliaryReference S₀ c) :
    ∀ f ∈ axisReferenceFootprint 0 (auxiliaryReference S₀) (nbhd2 {axisPlanePoint 0 c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let T := X.history.lower.intermediate
  let φ := auxiliaryReference S₀
  have hactive : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 :=
    fun hn => hd (congrFun (X.outerStep.1 hn) c)
  have hφ := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀)
  exact lowerCollar_in_lift P root 0
    (axisHeightGraph_of_antitone 2 T (sosBudget_graph_antitone T X.history.lower.intermediateHmsos.1)
      (hasFiberEndsTwo_iff.mpr X.history.lower.intermediatePeriodic.2))
    (axisHeightGraph_of_antitone 2 φ (hφ 2)
      (hasFiberEndsTwo_iff.mpr (auxiliaryReference_hasVerticalEnds S₀ h₃)))
    (axisHeightGraph_of_antitone 0 φ (hφ 0) (auxiliaryReference_hasFiberEnds S₀ 0 hactive))
    (fun x hx j => hW (auxiliaryLiftFirst_stageChange_in_window X T (Or.inl rfl)
      x hx (hexTri_mem_projection x j)))
    (fun _ hx f hf => outerSingleton_supported X P hW hx f hf)
    hc hd

/-- The complete inner sorting collar of an anchored change lies in its
pattern lift, including the new faces of the intermediate surface
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
private theorem innerCollar_in_lift
    (root : P.liftSupport) {c : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hd : X.history.lower.finalSurface c ≠ X.history.lower.intermediate c) :
    ∀ f ∈ axisReferenceFootprint 1 X.history.lower.intermediate (nbhd2 {axisPlanePoint 1 c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  let T := X.history.lower.intermediate
  let S := X.history.lower.finalSurface
  have hactive : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 :=
    fun hn => hd (congrFun (X.innerStep.1 hn) c)
  have support (x : Cube) (hx : S x ≠ T x) (j : Fin 6) : hexTri x j ∈ P.liftSupport := by
    apply hW
    by_cases ht : T x = auxiliaryReference S₀ x
    · exact auxiliaryLiftFirst_stageChange_in_window X S (Or.inr (Or.inl rfl))
        x (fun he => hx (he.trans ht.symm)) (hexTri_mem_projection x j)
    · exact auxiliaryLiftFirst_stageChange_in_window X T (Or.inl rfl)
        x ht (hexTri_mem_projection x j)
  exact lowerCollar_in_lift P root 1
    (axisHeightGraph_of_antitone 2 S X.history.lower.finalSos
      (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2))
    (axisHeightGraph_of_antitone 2 T (sosBudget_graph_antitone T X.history.lower.intermediateHmsos.1)
      (hasFiberEndsTwo_iff.mpr X.history.lower.intermediatePeriodic.2))
    (axisHeightGraph_of_antitone 1 T (sosBudget_hmsos_antitone T X.history.lower.intermediateHmsos)
      (X.innerStep.2 hactive).2.1)
    support
    (fun _ hx f hf => innerSingleton_supported X P hW hx f hf)
    hc hd

/-- Each actual outer support lift, its sorting collar and its changed cubes
belong to one diagonal component in the revised expanded window (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_outer_diagonalComponent
    (h₃ : 0 < lozengeCount S₀.n S₀.Θ₁ S₀.Θ₂ S₀.matching 2)
    (d : CylHistoryOuterDefect H) {a : Square}
    (ha : a ∈ cylAxisSupportLift G 0 d.val.support) :
    ∃ root : P.liftSupport,
      (∀ f ∈ cylLiftFirstComponentFaces G 0 R d.val.support a,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) ∧
      (∀ c, axisPlanePoint 0 c ∈ cylLiftedSupportComponent G 0 d.val.support a →
        (H).intermediate c ≠ R c → IsWCube (P.liftComponent root) c) := by
  have h₀ : lozengeCount S₀.n S₀.Θ₁ S₀.Θ₂ S₀.matching 0 ≠ 0 :=
    fun he => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).1 he)
  have hg := axisHeightGraph_of_antitone 0 R (auxiliaryReference_isMonotone S₀).1
    (auxiliaryReference_hasFiberEnds S₀ 0 h₀)
  obtain ⟨root, hroot⟩ := cylLiftFirstComponentFaces_diagonalComponent G 0 _ _ hg _ ha P
    (fun f hf v hv => hW (auxiliaryLiftFirst_outerFace_in_window X d f
      (Set.mem_iUnion₂.mpr ⟨a, ha, hf⟩) hv))
  refine ⟨root, hroot, fun c hc hchange => ?_⟩
  exact changedCube_in_collar_lift G 0 _ _ hg _ _ P root hroot c hc
    (fun j => hW (auxiliaryLiftFirst_stageChange_in_window X _ (Or.inl rfl) c hchange
      (hexTri_mem_projection c j)))
    (fun r hr => outerCollar_in_lift X P hW r h₃ hr hchange)

/-- The lifted inner collar on the actual intermediate graph and the associated
changed cubes lie in one diagonal component of the revised window (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_inner_diagonalComponent
    (d : CylHistoryInnerDefect H) {a : Square}
    (ha : a ∈ cylAxisSupportLift G 1 d.val.support) :
    ∃ root : P.liftSupport,
      (∀ f ∈ cylLiftFirstComponentFaces G 1 (H).intermediate d.val.support a,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) ∧
      (∀ c, axisPlanePoint 1 c ∈ cylLiftedSupportComponent G 1 d.val.support a →
        (H).finalSurface c ≠ (H).intermediate c → IsWCube (P.liftComponent root) c) := by
  have h₁ : lozengeCount S₀.n S₀.Θ₁ S₀.Θ₂ S₀.matching 1 ≠ 0 :=
    fun he => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).2 he)
  have hg := axisHeightGraph_of_antitone 1 (H).intermediate
    (antitoneIn1_of_hmsosSurface (H).intermediateHmsos) (X.innerStep.2 h₁).2.1
  obtain ⟨root, hroot⟩ := cylLiftFirstComponentFaces_diagonalComponent G 1 _ _ hg _ ha P
    (fun f hf v hv => hW (auxiliaryLiftFirst_innerFace_in_window X d f
      (Set.mem_iUnion₂.mpr ⟨a, ha, hf⟩) hv))
  refine ⟨root, hroot, fun c hc hchange => ?_⟩
  have support (j : Fin 6) : hexTri c j ∈ P.liftSupport := by
    apply hW
    by_cases ht : (H).intermediate c = R c
    · exact auxiliaryLiftFirst_stageChange_in_window X _ (Or.inr (Or.inl rfl)) c
        (fun he => hchange (he.trans ht.symm)) (hexTri_mem_projection c j)
    · exact auxiliaryLiftFirst_stageChange_in_window X _ (Or.inl rfl) c ht (hexTri_mem_projection c j)
  exact changedCube_in_collar_lift G 1 _ _ hg _ _ P root hroot c hc support
    (fun r hr => innerCollar_in_lift X P hW r hr hchange)

/-- The actual third-stage collar and its changed cubes belong to one diagonal
component of the revised expanded window, including distant changes (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_third_diagonalComponent
    (d : ↥X.history.verticalDefects) {a : Square}
    (ha : a ∈ cylAxisSupportLift G 2 d.val.support) :
    ∃ root : P.liftSupport,
      (∀ f ∈ cylLiftFirstComponentFaces G 2 (H).finalSurface d.val.support a,
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root) ∧
      (∀ c, axisPlanePoint 2 c ∈ cylLiftedSupportComponent G 2 d.val.support a →
        X.history.interface c ≠ (H).finalSurface c → IsWCube (P.liftComponent root) c) := by
  have hg := axisHeightGraph_of_antitone 2 (H).finalSurface (H).finalSos
    (hasFiberEndsTwo_iff.mpr (H).finalPeriodic.2)
  obtain ⟨root, hroot⟩ := cylLiftFirstComponentFaces_diagonalComponent G 2 _ _ hg _ ha P
    (fun f hf v hv => hW (auxiliaryLiftFirst_thirdFace_in_window X d f
      (Set.mem_iUnion₂.mpr ⟨a, ha, hf⟩) hv))
  refine ⟨root, hroot, fun c hc hchange => ?_⟩
  have support (j : Fin 6) : hexTri c j ∈ P.liftSupport := by
    apply hW
    by_cases ht : (H).finalSurface c = R c
    · exact auxiliaryLiftFirst_stageChange_in_window X _ (Or.inr (Or.inr rfl)) c
        (fun he => hchange (he.trans ht.symm)) (hexTri_mem_projection c j)
    · exact auxiliaryLiftFirst_stageChange_in_window X _ (Or.inr (Or.inl rfl)) c ht
        (hexTri_mem_projection c j)
  exact changedCube_in_collar_lift G 2 _ _ hg _ _ P root hroot c hc support
    (fun r hr => thirdStageCollar_in_lift X P hW r hr hchange)

end Actual

end
end TiltedIsing.Impl.RG
