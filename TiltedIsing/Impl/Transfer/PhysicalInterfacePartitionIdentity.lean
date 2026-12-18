-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBandReweighting
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceOrbitCorrespondence
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceLawTranslation
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceVolumeTranslation
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceGroundStateRatio
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Common strip identity for the physical interface partition

The physical rooted and diagonal strip comparison used in
eq. (6.11) [`eq:physical-partition-ratio`], the proof of Proposition 6.19 [`prop:physical-interface-law`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer.SosSorting
noncomputable section
open scoped Classical BigOperators

private theorem physicalInterface_tetris_cubeTranslate
    {n Θ₁ Θ₂ : ℕ+} (K : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K)
    (v : Cube) (i : Fin 3) :
    tetris i (physicalInterfaceCubeTranslate v σ) =
      physicalInterfaceCubeTranslate v (tetris i σ) := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K σ hσ i
  funext c
  have ht := tetris_translate i σ hends (-v) c
  change tetris i (fun x => σ (x + -v)) c = tetris i σ (c + -v) at ht
  change tetris i (fun x => σ (x - v)) c = tetris i σ (c-v)
  convert ht using 1 <;> congr 1 <;> ext <;>
    simp [Prod.sub_def, Prod.add_def, sub_eq_add_neg]

/-- The full three-stage interface image commutes with physical translations.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceImage_cubeTranslate {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (v : Cube) :
    (physicalInterfaceCubeTranslateAction v I).image =
      physicalInterfaceCubeTranslate v I.image := by
  obtain ⟨K,hK,_⟩ := I.2
  have hτ2 : tetris 2 I.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have hτ1 : tetris 1 (tetris 2 I.1) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ K (tetris 2 I.1) hτ2 1
  calc
    (physicalInterfaceCubeTranslateAction v I).image =
        tetris 0 (tetris 1 (tetris 2 (physicalInterfaceCubeTranslate v I.1))) := rfl
    _ = tetris 0 (tetris 1 (physicalInterfaceCubeTranslate v (tetris 2 I.1))) := by
      rw [physicalInterface_tetris_cubeTranslate K I.1 hK v 2]
    _ = tetris 0 (physicalInterfaceCubeTranslate v (tetris 1 (tetris 2 I.1))) := by
      rw [physicalInterface_tetris_cubeTranslate K (tetris 2 I.1) hτ2 v 1]
    _ = physicalInterfaceCubeTranslate v (tetris 0 (tetris 1 (tetris 2 I.1))) := by
      rw [physicalInterface_tetris_cubeTranslate K (tetris 1 (tetris 2 I.1)) hτ1 v 0]

/-- The interface image is the graph of the completely sorted SOS height.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfaceImage_eq_sosSpin_final {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    I.image = sosSpin (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I)) := by
  let H := physicalInterfaceThirdStageHeight I
  obtain ⟨K,hK,_⟩ := I.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K I.1 hK 2
  have hthird : tetris 2 I.1 = sosSpin H := by
    have hgraph := tetris_vertical_graph I.1 hends
    funext c
    rcases c with ⟨x,y,z⟩
    exact hgraph (x,y) z
  have hsort := physicalSosSorting_configurations n Θ₁ Θ₂ H
    (physicalInterfaceThirdStageHeight_periodic I)
  change tetris 0 (tetris 1 (tetris 2 I.1)) =
    sosSpin (physicalSosFinalHeight H)
  calc
    tetris 0 (tetris 1 (tetris 2 I.1)) =
        tetris 0 (tetris 1 (occupiedCubeConfiguration H)) := by
          rw [hthird]
          rfl
    _ = occupiedCubeConfiguration (physicalSosFinalHeight H) := hsort.2.symm
    _ = sosSpin (physicalSosFinalHeight H) := rfl

def physicalInterfaceThirdStageHeightClass {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : PhysicalSosHeightClass n Θ₁ Θ₂ :=
  ⟨physicalInterfaceThirdStageHeight I, physicalInterfaceThirdStageHeight_periodic I⟩

abbrev PhysicalInterfaceThirdStageHistoryFiber {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) :=
  {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ //
    physicalInterfaceThirdStageHeightClass I = S}

def physicalInterfaceDiagonalSosSigmaEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ ≃
      Σ S : PhysicalSosDiagonalStrip n Θ₁ Θ₂,
        PhysicalInterfaceThirdStageHistoryFiber S.1 := by
  let f := physicalInterfaceThirdStageHeightClass (n:=n) (Θ₁:=Θ₁) (Θ₂:=Θ₂)
  let e := (Equiv.sigmaFiberEquiv f).symm
  let p : UnboundedBubbleFreeInterface n Θ₁ Θ₂ → Prop := fun I =>
    0 ≤ physicalInterfaceThirdStageVolume n I ∧
      physicalInterfaceThirdStageVolume n I <
        (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ)
  let qHeight : PhysicalSosHeightClass n Θ₁ Θ₂ → Prop := fun S =>
    0 ≤ physicalHmsosVolume n S.1 ∧
      physicalHmsosVolume n S.1 <
        (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ)
  let q : (Σ S : PhysicalSosHeightClass n Θ₁ Θ₂,
      PhysicalInterfaceThirdStageHistoryFiber S) → Prop := fun x => qHeight x.1
  have hq (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : p I ↔ q (e I) := by
    rfl
  exact (e.subtypeEquiv hq).trans
    (Equiv.subtypeSigmaEquiv
      (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ =>
        PhysicalInterfaceThirdStageHistoryFiber S) qHeight)

theorem physicalInterfaceCubeTranslate_add
    (v w : Cube) (σ : Cube → Bool) :
    physicalInterfaceCubeTranslate v (physicalInterfaceCubeTranslate w σ) =
      physicalInterfaceCubeTranslate (v+w) σ := by
  funext c
  change σ ((c-v)-w) = σ (c-(v+w))
  congr 1
  ext <;> simp [Prod.sub_def, Prod.add_def] <;> ring

theorem physicalInterfaceCubeTranslateAction_add
    {n Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂)
    (v w : Cube) :
    physicalInterfaceCubeTranslateAction v
        (physicalInterfaceCubeTranslateAction w I) =
      physicalInterfaceCubeTranslateAction (v+w) I := by
  apply Subtype.ext
  exact physicalInterfaceCubeTranslate_add v w I.1

theorem physicalInterfaceCubeTranslateAction_zero
    {n Θ₁ Θ₂ : ℕ+} (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceCubeTranslateAction (0,0,0) I = I := by
  apply Subtype.ext
  funext c
  change I.1 (c-(0,0,0)) = I.1 c
  rw [show c-(0,0,0) = c by ext <;> simp [Prod.sub_def]]

theorem diagonalTilingVolumeLift_sosSpin (n Θ₁ Θ₂ : ℕ+)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    sosSpin (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) =
      physicalInterfaceCubeTranslate
        (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
          diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
          diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
        (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) := by
  let H := diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
  have hphys : H ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).1
  have hroot : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
    rw [physicalHmsosRootingClass_eq_periods]
    exact hphys
  let S : PhysicalSosHeightClass n Θ₁ Θ₂ := ⟨H,hroot.1⟩
  have hmono : physicalSosMonotone H :=
    physicalInterface_diagonalTilingVolumeLift_monotone n Θ₁ Θ₂ M
  have hsort := physicalInterface_monotoneSortingFixed H hroot.1 hmono
  have hfixed := physicalSosFinal_fixed S
  rw [hsort] at hfixed
  have himage := (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2).2
  calc
    sosSpin H = occupiedCubeConfiguration H := rfl
    _ = rootingT1Config H := hfixed.symm
    _ = physicalHmsosCubeTranslate
          (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
            diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
            diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
          (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) := himage
    _ = _ := rfl

theorem physicalInterface_finalHeight_eq_lift_of_image
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂)
    (himage : I.image = physicalInterfaceCubeTranslate
      (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
        diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
        diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
      (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1))) :
    physicalSosFinalHeight (physicalInterfaceThirdStageHeight I) =
      diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 := by
  have hLift := diagonalTilingVolumeLift_sosSpin n Θ₁ Θ₂ M
  have hspin : sosSpin (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I)) =
      sosSpin (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) := by
    calc
      sosSpin (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I)) = I.image :=
        (physicalInterfaceImage_eq_sosSpin_final I).symm
      _ = physicalInterfaceCubeTranslate
        (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
          diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
          diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
        (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) := himage
      _ = sosSpin (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) := hLift.symm
  apply physicalSosHeight_eq_of_graph_eq
  change occupiedCubeConfiguration
      (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I)) =
    occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) at hspin
  exact hspin

abbrev PhysicalInterfaceMatchingHistoryFiber {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  Σ S : PhysicalSosMatchingFiber n Θ₁ Θ₂ M,
    PhysicalInterfaceThirdStageHistoryFiber S.1

def physicalInterfaceMatchingFiberToSosHistory
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    InterfaceMatchingFiber M.1 → PhysicalSosMatchingFiber n Θ₁ Θ₂ M := by
  intro J
  let k := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2
  let I := physicalInterfaceCubeTranslateAction (k,k,k) J.1
  have himage : I.image = physicalInterfaceCubeTranslate (k,k,k) J.1.image :=
    physicalInterfaceImage_cubeTranslate J.1 (k,k,k)
  have hfinal := physicalInterface_finalHeight_eq_lift_of_image M I (by
    simpa [I] using himage.trans (congrArg (physicalInterfaceCubeTranslate (k,k,k)) J.2))
  exact ⟨physicalInterfaceThirdStageHeightClass I, hfinal⟩

/-- Re-rooting each interface history by its diagonal volume identifies the
complete histories over a matching with the exact three-step image fiber.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceMatchingHistoryFiberEquiv
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    PhysicalInterfaceMatchingHistoryFiber M ≃ InterfaceMatchingFiber M.1 := by
  let f := physicalInterfaceMatchingFiberToSosHistory M
  let JFiber (S : PhysicalSosMatchingFiber n Θ₁ Θ₂ M) :=
    {J : InterfaceMatchingFiber M.1 // f J = S}
  let eFiber (S : PhysicalSosMatchingFiber n Θ₁ Θ₂ M) : JFiber S ≃
      PhysicalInterfaceThirdStageHistoryFiber S.1 := by
    let v : Cube := (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
    let w : Cube := (-diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      -diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      -diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
    refine {
      toFun := fun J => ⟨physicalInterfaceCubeTranslateAction v J.1.1, ?_⟩
      invFun := fun I => ⟨⟨physicalInterfaceCubeTranslateAction w I.1, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
    · change physicalInterfaceThirdStageHeightClass
        (physicalInterfaceCubeTranslateAction v J.1.1) = S.1
      exact congrArg (fun X : PhysicalSosMatchingFiber n Θ₁ Θ₂ M => X.1) J.2
    · have himage := physicalInterfaceImage_cubeTranslate I.1 w
      have hfinal := physicalInterfaceImage_eq_sosSpin_final I.1
      have hheight : physicalInterfaceThirdStageHeight I.1 = S.1.1 := by
        change (physicalInterfaceThirdStageHeightClass I.1).1 = S.1.1
        exact congrArg (fun X : PhysicalSosHeightClass n Θ₁ Θ₂ => X.1) I.2
      have htarget : (physicalInterfaceCubeTranslateAction w I.1).image =
          matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1) := by
        rw [himage, hfinal, hheight, S.2, diagonalTilingVolumeLift_sosSpin]
        rw [physicalInterfaceCubeTranslate_add]
        have hvw : w + v = (0,0,0) := by
          ext <;> dsimp [v,w] <;> simp
        rw [hvw]
        funext c
        change matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1)
          (c-(0,0,0)) = _
        rw [show c-(0,0,0) = c by ext <;> simp [Prod.sub_def]]
      exact htarget
    · apply Subtype.ext
      change physicalInterfaceThirdStageHeightClass
        (physicalInterfaceCubeTranslateAction v
          (physicalInterfaceCubeTranslateAction w I.1)) = S.1
      rw [physicalInterfaceCubeTranslateAction_add]
      have hwv : v + w = (0,0,0) := by
        ext <;> dsimp [v,w] <;> simp
      rw [hwv, physicalInterfaceCubeTranslateAction_zero]
      exact I.2
    · intro J
      apply Subtype.ext
      apply Subtype.ext
      change physicalInterfaceCubeTranslateAction w
        (physicalInterfaceCubeTranslateAction v J.1.1) = J.1.1
      rw [physicalInterfaceCubeTranslateAction_add]
      have hwv : w + v = (0,0,0) := by
        ext <;> dsimp [v,w] <;> simp
      rw [hwv, physicalInterfaceCubeTranslateAction_zero]
    · intro I
      apply Subtype.ext
      change physicalInterfaceCubeTranslateAction v
        (physicalInterfaceCubeTranslateAction w I.1) = I.1
      rw [physicalInterfaceCubeTranslateAction_add]
      have hvw : v + w = (0,0,0) := by
        ext <;> dsimp [v,w] <;> simp
      rw [hvw, physicalInterfaceCubeTranslateAction_zero]
  exact (Equiv.sigmaCongrRight eFiber).symm.trans (Equiv.sigmaFiberEquiv f)

/-- The weighted sum over the diagonal-normalized interface histories above a
matching is its exact three-step image weight. §6.5.1 [`sec:interface-rooting`]. -/
theorem physicalInterface_matchingHistoryFiberWeight_eq {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    (∑' P : PhysicalInterfaceMatchingHistoryFiber M,
      interfacePerturbedWeight U β hn M.1 M.2 P.2.1) =
      interfaceImageWeight U β hn M.1 M.2 := by
  let e := physicalInterfaceMatchingHistoryFiberEquiv M
  let v : Cube := (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
    diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
    diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
  let w : Cube := (-diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
    -diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
    -diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2)
  have hweight (P : PhysicalInterfaceMatchingHistoryFiber M) :
      interfacePerturbedWeight U β hn M.1 M.2 (e P).1 =
        interfacePerturbedWeight U β hn M.1 M.2 P.2.1 := by
    have he : (e P).1 = physicalInterfaceCubeTranslateAction w P.2.1 := by
      rfl
    rw [he]
    exact physicalInterfacePerturbedWeight_cubeTranslate U β hn M.1 M.2
      P.2.1 w
  calc
    _ = ∑' P : PhysicalInterfaceMatchingHistoryFiber M,
        interfacePerturbedWeight U β hn M.1 M.2 (e P).1 := by
          apply tsum_congr
          intro P
          exact (hweight P).symm
    _ = ∑' J : InterfaceMatchingFiber M.1,
        interfacePerturbedWeight U β hn M.1 M.2 J.1 :=
          e.tsum_eq (fun J => interfacePerturbedWeight U β hn M.1 M.2 J.1)
    _ = interfaceImageWeight U β hn M.1 M.2 := by
          symm
          exact interfaceImageWeight_eq U β hn M.1 M.2

/-- The diagonal interface strip disintegrates into matching-indexed complete
SOS histories, each carrying its full bubble-free interface fiber.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceDiagonalMatchingHistoryEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ ≃
      Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        PhysicalInterfaceMatchingHistoryFiber M := by
  let eI := physicalInterfaceDiagonalSosSigmaEquiv n Θ₁ Θ₂
  let eS := physicalSosMatchingFiberEquiv n Θ₁ Θ₂
  let eBase := Equiv.sigmaCongrLeft'
    (β := fun S : PhysicalSosDiagonalStrip n Θ₁ Θ₂ =>
      PhysicalInterfaceThirdStageHistoryFiber S.1) eS
  let eAssoc := Equiv.sigmaAssoc
    (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
      fun S : PhysicalSosMatchingFiber n Θ₁ Θ₂ M =>
        PhysicalInterfaceThirdStageHistoryFiber (eS.symm ⟨M,S⟩).1)
  exact eI.trans (eBase.trans eAssoc)

/-- Disintegrating the matching-indexed strip sum gives the sum of the exact
three-step image weights, with each matching carrying its own reference.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterface_diagonalStripWeight_eq_imageWeights {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) :
    (∑' P : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        PhysicalInterfaceMatchingHistoryFiber M),
      interfacePerturbedWeight U β hn P.1.1 P.1.2 P.2.2.1) =
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        interfaceImageWeight U β hn M.1 M.2 := by
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro M
  exact physicalInterface_matchingHistoryFiberWeight_eq U β hn M

/-- Rooting by the third-stage height is the quotient of the physical vertical
translation action, represented by its `n²`-wide common-volume strip.
Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterface_verticalWindowEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalInterfaceVerticalStrip n Θ₁ Θ₂ ≃
      PhysicalInterfaceRoot n Θ₁ Θ₂ := by
  let V := fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I
  let d : ℤ := ((n : ℕ) : ℤ)^2
  let a := fun k : ℤ => physicalInterfaceVerticalAction (n := n)
    (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
  have hd : 0 < d := by dsimp [d]; positivity
  have hV (k : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      V (a k I) = V I + d*k := by
    have h := physicalInterfaceThirdStageVolume_vertical n I k
    dsimp [V, a, d]
    nlinarith
  have ha (k l : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      a k (a l I) = a (k+l) I := by
    exact physicalInterfaceVerticalAction_comp k l I
  have h0 (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : a 0 I = I :=
    physicalInterfaceVerticalAction_zero I
  refine {
    toFun := fun I => physicalInterfaceRootOf I.1
    invFun := fun I => ⟨a (-(V I.1 / d)) I.1, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change 0 ≤ V (a (-(V I.1 / d)) I.1) ∧
      V (a (-(V I.1 / d)) I.1) < d
    rw [hV]
    have he := Int.emod_add_mul_ediv (V I.1) d
    have h0' := Int.emod_nonneg (V I.1) hd.ne'
    have h1' := Int.emod_lt_of_pos (V I.1) hd
    constructor <;> nlinarith
  · intro I
    apply Subtype.ext
    change a (-(V (physicalInterfaceRootOf I.1) / d))
        (physicalInterfaceRootOf I.1).1 = I.1
    have hVroot : V (physicalInterfaceRootOf I.1) =
        V I.1 + d * (-physicalInterfaceRootHeight I.1) := by
      change V (a (-physicalInterfaceRootHeight I.1) I.1) = _
      rw [hV]
    have hdiv : V (physicalInterfaceRootOf I.1) / d =
        -physicalInterfaceRootHeight I.1 := by
      rw [hVroot]
      rw [Int.add_mul_ediv_left _ _ hd.ne']
      rw [Int.ediv_eq_zero_of_lt I.2.1 I.2.2]
      omega
    rw [hdiv]
    change a (-(-physicalInterfaceRootHeight I.1))
        (a (-physicalInterfaceRootHeight I.1) I.1) = I.1
    rw [neg_neg, ha, add_neg_cancel, h0]
  · intro I
    change physicalInterfaceRootOf
        (a (-(V I.1 / d)) I.1) = I
    rw [physicalInterfaceRootOf_action, physicalInterfaceRootOf_root]

/-- An invariant summable weight has the same mass per unit volume in physical
and diagonal strips; the factor is the ratio `n²/N₀`.
This is the interface version of `physicalSos_strip_ratio`.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterface_stripWeightRatio
    {n Θ₁ Θ₂ : ℕ+}
    (w : UnboundedBubbleFreeInterface n Θ₁ Θ₂ → ℝ)
    (hwv : ∀ k I, w (physicalInterfaceVerticalAction k I) = w I)
    (hwd : ∀ k I, w (physicalInterfaceCubeTranslateAction (k,k,k) I) = w I)
    (hwpos : ∀ I, 0 ≤ w I)
    (hwroot : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => w I.1)) :
    Summable (fun I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ => w I.1) ∧
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, w I.1) =
      (((n : ℕ) : ℝ)^2 /
        ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        ∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂, w I.1 := by
  let V := fun I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ =>
    physicalInterfaceThirdStageVolume n I
  let a := fun k : ℤ => physicalInterfaceVerticalAction (n := n)
    (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
  let b := fun k : ℤ => physicalInterfaceCubeTranslateAction (n := n)
    (Θ₁ := Θ₁) (Θ₂ := Θ₂) (k,k,k)
  let d : ℕ := (n : ℕ)^2
  let e : ℕ := (n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ))
  have hd : (0 : ℤ) < (d : ℤ) := by dsimp [d]; positivity
  have he : (0 : ℤ) < (e : ℤ) := by dsimp [e]; positivity
  have hVa (k I) : V (a k I) = V I + (d : ℤ)*k := by
    have h := physicalInterfaceThirdStageVolume_vertical n I k
    dsimp [V,a,d]
    nlinarith
  have hVb (k I) : V (b k I) = V I + (e : ℤ)*k := by
    have h := physicalInterfaceThirdStageVolume_cubeTranslateDiagonal I k
    change physicalInterfaceThirdStageVolume n
      (physicalInterfaceCubeTranslateAction (k,k,k) I) -
        physicalInterfaceThirdStageVolume n I = _ at h
    dsimp [V,b]
    have heq : (e : ℤ) =
        (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ) := by simp [e]
    rw [heq]
    linarith [h]
  have ha (k l I) : a k (a l I) = a (k+l) I :=
    physicalInterfaceVerticalAction_comp k l I
  have hb (k l I) : b k (b l I) = b (k+l) I := by
    apply Subtype.ext
    funext c
    change I.1 ((c-(k,k,k))-(l,l,l)) =
      I.1 (c-(k+l,k+l,k+l))
    have hcoord : (c-(k,k,k))-(l,l,l) = c-(k+l,k+l,k+l) := by
      ext <;> simp [Prod.sub_def] <;> ring
    exact congrArg I.1 hcoord
  have h0a (I) : a 0 I = I := physicalInterfaceVerticalAction_zero I
  have h0b (I) : b 0 I = I := by
    apply Subtype.ext
    change physicalInterfaceCubeTranslate (0,0,0) I.1 = I.1
    funext c
    change I.1 (c-(0,0,0)) = I.1 c
    exact congrArg I.1 (by ext <;> simp [Prod.sub_def])
  have wva (k I) : w (a k I) = w I := hwv k I
  have wvb (k I) : w (b k I) = w I := hwd k I
  have hsV : Summable (fun I : PhysicalInterfaceVerticalStrip n Θ₁ Θ₂ => w I.1) := by
    let ev := physicalInterface_verticalWindowEquiv n Θ₁ Θ₂
    have hroot : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => w I.1) := hwroot
    have hs := ev.summable_iff.mpr hroot
    apply hs.congr
    intro I
    change w (physicalInterfaceRootOf I.1).1 = w I.1
    exact hwv (-physicalInterfaceRootHeight I.1) I.1
  have hsD := chargeWindow_summable_other V a d e hd he hVa ha h0a w wva hwpos hsV
  have hratio := chargeWindow_compare V a b d e hd he hVa hVb ha hb h0a h0b
    w wva wvb hsV hsD
  have hrootSum :
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, w I.1) =
        ∑' I : PhysicalInterfaceVerticalStrip n Θ₁ Θ₂, w I.1 := by
    let ev := physicalInterface_verticalWindowEquiv n Θ₁ Θ₂
    symm
    calc
      (∑' I : PhysicalInterfaceVerticalStrip n Θ₁ Θ₂, w I.1) =
          ∑' I : PhysicalInterfaceVerticalStrip n Θ₁ Θ₂, w (ev I).1 := by
            apply tsum_congr
            intro I
            change w I.1 = w (physicalInterfaceRootOf I.1).1
            exact (hwv (-physicalInterfaceRootHeight I.1) I.1).symm
      _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, w I.1 :=
        ev.tsum_eq (fun I => w I.1)
  refine ⟨hsD, ?_⟩
  calc
    (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, w I.1) =
        ∑' I : PhysicalInterfaceVerticalStrip n Θ₁ Θ₂, w I.1 := hrootSum
    _ = (((n : ℕ) : ℝ)^2 /
        ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        ∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂, w I.1 := by
      simpa [PhysicalInterfaceVerticalStrip, PhysicalInterfaceDiagonalStrip,
        d,e,V,a,b] using hratio

/-- The physical rooted partition is the `n²/N₀` multiple of the sum of the
matching-indexed image weights, §6.5.1 [`sec:interface-rooting`]. -/
theorem physicalInterface_partitionIdentity {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
      ∀ β : ℝ, β₀ ≤ β →
      physicalInterfaceRootPartitionENN U β hn φ hφ =
        ENNReal.ofReal (((n : ℕ) : ℝ)^2 /
          ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
          ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
            interfaceImageWeight U β hn M.1 M.2 := by
  obtain ⟨β₀, hfinite⟩ := physicalInterfaceLaw_rootedFiniteness U
  refine ⟨β₀, ?_⟩
  intro n Θ₁ Θ₂ hn φ hφ β hβ
  let w : UnboundedBubbleFreeInterface n Θ₁ Θ₂ → ℝ := fun I =>
    (interfacePerturbedWeight U β hn φ hφ I).toReal
  have hwroot : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => w I.1) := by
    simpa [w] using
      (ENNReal.summable_toReal (hfinite hn φ hφ β hβ) :
        Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
          (interfacePerturbedWeight U β hn φ hφ I.1).toReal))
  have hweight (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      ENNReal.ofReal (w I) = interfacePerturbedWeight U β hn φ hφ I := by
    simp [w, interfacePerturbedWeight]
  have hwpos (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : 0 ≤ w I := by
    exact ENNReal.toReal_nonneg
  have hwv (k : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      w (physicalInterfaceVerticalAction k I) = w I := by
    change (interfacePerturbedWeight U β hn φ hφ
      (physicalInterfaceVerticalAction k I)).toReal = _
    exact congrArg ENNReal.toReal
      (physicalInterfacePerturbedWeight_vertical U β hn φ hφ I k)
  have hwd (k : ℤ) (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
      w (physicalInterfaceCubeTranslateAction (k,k,k) I) = w I := by
    change (interfacePerturbedWeight U β hn φ hφ
      (physicalInterfaceCubeTranslateAction (k,k,k) I)).toReal = _
    exact congrArg ENNReal.toReal
      (physicalInterfacePerturbedWeight_cubeTranslate U β hn φ hφ I (k,k,k))
  have hratio := physicalInterface_stripWeightRatio w hwv hwd hwpos hwroot
  let r : ℝ := ((n : ℕ) : ℝ)^2 /
    ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrootEnn : physicalInterfaceRootPartitionENN U β hn φ hφ =
      ENNReal.ofReal (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, w I.1) := by
    unfold physicalInterfaceRootPartitionENN
    have hfiniteRoot :
        (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn φ hφ I.1) ≠ (⊤ : ENNReal) :=
      hfinite hn φ hφ β hβ
    calc
      (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn φ hφ I.1) =
        ENNReal.ofReal ((∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn φ hφ I.1).toReal) :=
            (ENNReal.ofReal_toReal hfiniteRoot).symm
      _ = ENNReal.ofReal (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, w I.1) := by
            exact congrArg ENNReal.ofReal (by
              simpa [w, interfacePerturbedWeight] using
                (ENNReal.tsum_toReal_eq (fun I => ENNReal.ofReal_ne_top)))
  have hfiniteDiag :
      (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
        interfacePerturbedWeight U β hn φ hφ I.1) ≠ (⊤ : ENNReal) := by
    have hsum :
        (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn φ hφ I.1) =
        ∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
          ENNReal.ofReal (w I.1) := by
      apply tsum_congr
      intro I
      exact (hweight I.1).symm
    rw [hsum]
    exact hratio.1.tsum_ofReal_ne_top
  have hdiagEnn :
      (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
        interfacePerturbedWeight U β hn φ hφ I.1) =
      ENNReal.ofReal (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂, w I.1) := by
    have htoReal := ENNReal.tsum_toReal_eq
      (f := fun I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂ =>
        interfacePerturbedWeight U β hn φ hφ I.1)
      (fun I => ENNReal.ofReal_ne_top)
    calc
      (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn φ hφ I.1) =
        ENNReal.ofReal ((∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn φ hφ I.1).toReal) :=
            (ENNReal.ofReal_toReal hfiniteDiag).symm
      _ = ENNReal.ofReal (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂, w I.1) := by
            exact congrArg ENNReal.ofReal (by simpa [w] using htoReal)
  let e := physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂
  have hdiagImages :
      (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
        interfacePerturbedWeight U β hn φ hφ I.1) =
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        interfaceImageWeight U β hn M.1 M.2 := by
    calc
      _ = ∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn (e I).1.1 (e I).1.2 (e I).2.2.1 := by
            apply tsum_congr
            intro I
            exact (physicalInterfacePerturbedWeight_matchingInvariant U β hn φ
              (e I).1.1 hφ (e I).1.2 (e I).2.2.1).symm
      _ = ∑' P : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          PhysicalInterfaceMatchingHistoryFiber M),
            interfacePerturbedWeight U β hn P.1.1 P.1.2 P.2.2.1 :=
          e.tsum_eq (fun P => interfacePerturbedWeight U β hn P.1.1 P.1.2 P.2.2.1)
      _ = ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          interfaceImageWeight U β hn M.1 M.2 :=
          physicalInterface_diagonalStripWeight_eq_imageWeights U β hn
  calc
    physicalInterfaceRootPartitionENN U β hn φ hφ =
        ENNReal.ofReal (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, w I.1) := hrootEnn
    _ = ENNReal.ofReal r *
        ENNReal.ofReal (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂, w I.1) := by
          rw [← ENNReal.ofReal_mul hr]
          exact congrArg ENNReal.ofReal (by simpa [r] using hratio.2)
    _ = ENNReal.ofReal r *
        (∑' I : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂,
          interfacePerturbedWeight U β hn φ hφ I.1) := by rw [hdiagEnn]
    _ = ENNReal.ofReal r *
        ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          interfaceImageWeight U β hn M.1 M.2 := by rw [hdiagImages]

/-!
## eq. (6.11) [`eq:physical-partition-ratio`]
(§6.5.1 [`sec:interface-rooting`])

Verbatim Lean statement:

```lean
theorem physicalInterface_partitionIdentity {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
      ∀ β : ℝ, β₀ ≤ β →
      physicalInterfaceRootPartitionENN U β hn φ hφ =
        ENNReal.ofReal (((n : ℕ) : ℝ)^2 /
          ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
          ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
            interfaceImageWeight U β hn M.1 M.2
```

* `U` is the displayed perturbation. The existential `β₀` precedes all torus data, so the
  threshold is uniform in `n`, the slopes, and the matching, as inherited from rooted finiteness.
* `∀ {n Θ₁ Θ₂} hn φ hφ` follows `β₀`; `φ hφ` select a reference whose choice is irrelevant on
  the full unbounded interface carrier.
* `∀ β, β₀ ≤ β` follows all torus data and expresses “sufficiently large inverse temperature.”
* The left side is the rooted physical partition. The right side is the `n²/N₀` factor times the
  sum of the exact image weights over all compatible matching references.
* The common strip ratio acts on unbounded interfaces; the diagonal history equivalence and
  `interfaceImageWeight_eq` disintegrate its diagonal strip into the stated matching sum.
-/

end
end TiltedIsing.Impl.Transfer
