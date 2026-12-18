-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryActualColumn
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartShift
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryComponentShift
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicDecorationShift

/-! # Spatial translation of the complete normalized SOS window observation -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosFamilyShiftTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance sosFamilyShiftComponentEq {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.1) : DecidableEq (SosOverlapComponent B φ hφ) :=
  Classical.decEq _

variable {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (B : SosEnlargedCoefficientScales n a b β)
    (h : twoStepHistory n a b φ hφ) (A : Finset HexVertex)

local notation "ψ" => sosLocalitySurfaceShift v φ
local notation "hψ" => sosLocalitySurfaceShift_monotone v φ hφ
local notation "h'" => sosLocalityHistoryShift v h
local notation "A'" => A.image (translateHex (-diagProj v))
local notation "e" => SimpleGraph.Iso.connectedComponentEquiv (sosPeriodicEnlargedHistoryGraphShift B v h)
local notation "t" => sosPeriodicTileTranslate n a b (-diagProj v)
local notation "f" => planarHistory_tileShift v

private theorem translatedTileImage_eq (P : Finset (PeriodicTile n a b)) :
    @Finset.image _ _ (Classical.decEq _) t P =
      @Finset.image _ _ instDecidableEqProd t P := by
  ext x
  exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).trans
    (@Finset.mem_image _ _ instDecidableEqProd _ _ _).symm

private theorem project_shiftedPattern (P : Finset (HexVertex × HexVertex)) :
    (P.image f).image (projectPeriodicTile n a b) =
      (P.image (projectPeriodicTile n a b)).image t := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun q _ => (sosPeriodicTileTranslate_project n a b (-diagProj v) q).symm)

private theorem triangleImage_classical (W : Finset HexVertex) :
    @Finset.image _ _ (Classical.decEq _) (quotientHex (diagonalLattice n a b)) W =
      W.image (quotientHex (diagonalLattice n a b)) := by
  ext x
  exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).trans Finset.mem_image.symm

private theorem observed_decoration_shift (K : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    sosPeriodicComponentDecoration B h' (e K) ∈
      (SosPhysicalRadiusHistoryChart.observeFamily hψ B (sosHistory_overlapGasEquiv B ψ hψ h') A').val ↔
    sosPeriodicComponentDecoration B h K ∈
      (SosPhysicalRadiusHistoryChart.observeFamily hφ B (sosHistory_overlapGasEquiv B φ hφ h) A).val := by
  rw [SosPhysicalRadiusHistoryChart.mem_observeFamily, SosPhysicalRadiusHistoryChart.mem_observeFamily]
  have h₁ := (sosHistory_overlapGasEquiv_mem_periodicComponent B h
    (sosPeriodicComponentDecoration B h K)).mpr ⟨K, rfl⟩
  have h₂ := (sosHistory_overlapGasEquiv_mem_periodicComponent B h'
    (sosPeriodicComponentDecoration B h' (e K))).mpr ⟨e K, rfl⟩
  simp only [h₁, h₂, true_and]
  rw [triangleImage_classical A', triangleImage_classical A]
  exact sosPeriodicReconstructionPattern_observed_shift B v h A K

private theorem completeObservation_failure_shift
    (C : SosPhysicalRadiusHistoryChart φ β r o)
    (D : SosPhysicalRadiusHistoryChart (sosLocalitySurfaceShift v φ) β r
      (o + realHex (-diagProj v))) :
    SosPhysicalRadiusHistoryChart.completeObservation hψ B D A' h' = SosPlanarHistoryObservation.failed ↔
      C.completeObservation hφ B A h = SosPlanarHistoryObservation.failed := by
  rw [SosPhysicalRadiusHistoryChart.completeObservation_eq_none_iff hψ B D A' h',
    SosPhysicalRadiusHistoryChart.completeObservation_eq_none_iff hφ B C A h]
  have htiles : D.tiles.image (projectPeriodicTile n a b) =
      (C.tiles.image (projectPeriodicTile n a b)).image t := by
    rw [sosPhysicalRadiusHistoryChart_tiles_shift hφ v C D]
    exact project_shiftedPattern v C.tiles
  have hcontained (K : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
      (sosPeriodicComponentDecoration B h' (e K)).1 ⊆ D.tiles.image (projectPeriodicTile n a b) ↔
        (sosPeriodicComponentDecoration B h K).1 ⊆ C.tiles.image (projectPeriodicTile n a b) := by
    change sosReconstructionPattern B h' (e K) ⊆ _ ↔ sosReconstructionPattern B h K ⊆ _
    rw [htiles, sosPeriodicReconstructionPattern_shift, ← translatedTileImage_eq v]
    exact Finset.image_subset_image_iff (t).injective
  constructor
  · rintro ⟨d, hd, hbad⟩
    have hd' := ((SosPhysicalRadiusHistoryChart.mem_observeFamily hψ B _ A' d).mp hd).1
    obtain ⟨L, rfl⟩ := (sosHistory_overlapGasEquiv_mem_periodicComponent B h' d).mp hd'
    obtain ⟨K, rfl⟩ := (e).surjective L
    exact ⟨_, (observed_decoration_shift hφ v B h A K).mp hd, mt (hcontained K).mpr hbad⟩
  · rintro ⟨d, hd, hbad⟩
    have hd' := ((SosPhysicalRadiusHistoryChart.mem_observeFamily hφ B _ A d).mp hd).1
    obtain ⟨K, rfl⟩ := (sosHistory_overlapGasEquiv_mem_periodicComponent B h d).mp hd'
    exact ⟨_, (observed_decoration_shift hφ v B h A K).mpr hd, mt (hcontained K).mp hbad⟩

/-- The actual complete observations in translated embedded charts
commute with the spatial action on normalized component codes. This
includes simultaneous failure when a queried component leaves the cutoff. -/
theorem sosPhysicalRadiusHistoryChart_completeObservation_shift
    (C : SosPhysicalRadiusHistoryChart φ β r o)
    (D : SosPhysicalRadiusHistoryChart (sosLocalitySurfaceShift v φ) β r
      (o + realHex (-diagProj v))) :
    SosPhysicalRadiusHistoryChart.completeObservation hψ B D A' h' =
      Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift v))
        (C.completeObservation hφ B A h) := by
  have hfailed := completeObservation_failure_shift hφ v B h A C D
  cases hF : C.completeObservation hφ B A h with
  | none => exact hfailed.mpr hF
  | some F =>
    cases hG : SosPhysicalRadiusHistoryChart.completeObservation hψ B D A' h' with
    | none =>
      have hn := (hfailed.mp hG).symm.trans hF
      change (none : Option (Finset SosPlanarHistoryCode)) = some F at hn
      cases hn
    | some G =>
      change C.completeObservation hφ B A h = SosPlanarHistoryObservation.ofCodes F at hF
      change SosPhysicalRadiusHistoryChart.completeObservation hψ B D A' h' = SosPlanarHistoryObservation.ofCodes G at hG
      obtain ⟨V, hV, hVF⟩ := C.exists_liftedFamily_of_completeObservation hφ B h A F hF
      obtain ⟨U, hU, hUG⟩ := D.exists_liftedFamily_of_completeObservation hψ B h' A' G hG
      let old := sosChartPeriodicComponent B φ hφ C.tiles V
      let new := sosChartPeriodicComponent B ψ hψ D.tiles U
      let oldCode := C.componentCode hφ B V
      let newCode := D.componentCode hψ B U
      have htiles := sosPhysicalRadiusHistoryChart_tiles_shift hφ v C D
      have himg {P Q : Finset (HexVertex × HexVertex)} (hP : P ⊆ C.tiles)
          (hQ : Q ⊆ D.tiles)
          (he : Q.image (projectPeriodicTile n a b) =
            (P.image (projectPeriodicTile n a b)).image t) :
          Q = P.image f := by
        have hP' : P.image f ⊆ D.tiles := by
          rw [htiles]
          exact Finset.image_subset_image hP
        have hproj : Set.InjOn (projectPeriodicTile n a b) (D.tiles : Set _) :=
          sosKernelPatternProjection_injective (planarHistory_reference ψ hψ)
            D.tiles D.inReference _ (r+1) D.tileMargin D.bounded
        have h := he.trans (project_shiftedPattern v P).symm
        exact (Finset.image_subset_image_iff_of_injOn hproj hQ hP').mp h.le |>.antisymm
          ((Finset.image_subset_image_iff_of_injOn hproj hP' hQ).mp h.ge)
      have hmatch (P : ↥V.1.val) (Q : ↥U.1.val)
          (K : (sosEnlargedOverlapGraph B h).ConnectedComponent)
          (hP : old P = sosPeriodicComponentDecoration B h K)
          (hQ : new Q = sosPeriodicComponentDecoration B h' (e K)) :
          newCode Q = (oldCode P).spatialShift v := by
        have hp := (sosPlanarWindowCollection_member C.tiles V.1 P).1
        have hq := (sosPlanarWindowCollection_member D.tiles U.1 Q).1
        have hpattern := congrArg Sigma.fst hQ
        change Q.1.image (projectPeriodicTile n a b) = sosReconstructionPattern B h' (e K) at hpattern
        rw [sosPeriodicReconstructionPattern_shift,
          ← (show P.1.image (projectPeriodicTile n a b) = sosReconstructionPattern B h K from
            congrArg Sigma.fst hP)] at hpattern
        rw [← translatedTileImage_eq v] at hpattern
        have hQ' := himg hp hq hpattern
        let x := (C.componentEquiv hφ B P.1 hp).symm (V.2 P)
        have hstates : (U.2 Q).1 = sosLocalityHistoryShift v (V.2 P).1 :=
          (congrArg (fun d : SosOverlapComponent B ψ hψ => d.2.1) hQ).trans
            ((sosPeriodicComponentDecoration_history_shift B h K v).trans
              (congrArg (sosLocalityHistoryShift v)
                (congrArg (fun d : SosOverlapComponent B φ hφ => d.2.1) hP.symm)))
        have hstrong (R : Finset (HexVertex × HexVertex)) (hR : R ⊆ D.tiles)
            (y : SosPeriodicContributingHistory B ψ hψ (R.image (projectPeriodicTile n a b)))
            (he : R = P.1.image f) (hy : y.1 = sosLocalityHistoryShift v (V.2 P).1) :
            (sosPlanarHistoryCode R ((D.componentEquiv hψ B R hR).symm y).1).normalize
                (planarHistory_reference ψ hψ) = (oldCode P).spatialShift v := by
          subst R
          apply sosRadiusHistoryChart_componentCode_shift hφ v B C D P.1 hp hR
            (sosPlanarWindowCollection_member C.tiles V.1 P).2 x
          rw [(C.componentEquiv hφ B P.1 hp).apply_symm_apply]
          exact hy
        exact hstrong Q.1 hq (U.2 Q) hQ' hstates
      apply congrArg (fun S : Finset SosPlanarHistoryCode => some S)
      change G = F.image (SosPlanarHistoryCode.spatialShift v)
      rw [hVF, hUG, Finset.image_image]
      ext d
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨Q, rfl⟩
        have hm : new Q ∈ (Finset.univ : Finset ↥U.1.val).image new :=
          Finset.mem_image_of_mem _ (Finset.mem_univ Q)
        have hn := hU.symm ▸ hm
        have hd := ((SosPhysicalRadiusHistoryChart.mem_observeFamily hψ B _ A' (new Q)).mp hn).1
        obtain ⟨L, hL⟩ := (sosHistory_overlapGasEquiv_mem_periodicComponent B h' (new Q)).mp hd
        obtain ⟨K, rfl⟩ := (e).surjective L
        have hobs := (observed_decoration_shift hφ v B h A K).mp (hL.symm ▸ hn)
        rw [hV] at hobs
        obtain ⟨P, _, hP⟩ := Finset.mem_image.mp hobs
        exact ⟨P, (hmatch P Q K hP hL.symm).symm⟩
      · rintro ⟨P, rfl⟩
        have hm : old P ∈ (Finset.univ : Finset ↥V.1.val).image old :=
          Finset.mem_image_of_mem _ (Finset.mem_univ P)
        have hn := hV.symm ▸ hm
        have hd := ((SosPhysicalRadiusHistoryChart.mem_observeFamily hφ B _ A (old P)).mp hn).1
        obtain ⟨K, hK⟩ := (sosHistory_overlapGasEquiv_mem_periodicComponent B h (old P)).mp hd
        have hobs := (observed_decoration_shift hφ v B h A K).mpr (hK.symm ▸ hn)
        rw [hU] at hobs
        obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp hobs
        exact ⟨Q, hmatch P Q K hK.symm hQ⟩

end
end TiltedIsing.Impl.Transfer
end
