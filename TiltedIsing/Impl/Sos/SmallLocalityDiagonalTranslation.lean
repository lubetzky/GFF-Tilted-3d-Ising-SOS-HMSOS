-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityWitnessTranslation

/-! # Diagonal lift ambiguity of actual enlarged SOS atoms

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The physical surface lift may be
translated diagonally without changing its projected tiling. Complete
histories and their actual selected witnesses are transported together.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A common diagonal translation leaves the whole projected reference
tiling unchanged, not merely the specified finite pattern. -/
theorem sosLocalitySpinShift_surfaceImage_diagonal (K : ℤ) (σ : Cube → Bool) :
    surfacePlaquetteImage (sosLocalitySpinShift (K,K,K) σ) = surfacePlaquetteImage σ := by
  have hf : ∀ (K : ℤ) (σ : Cube → Bool),
      surfacePlaquetteImage (sosLocalitySpinShift (K,K,K) σ) ⊆ surfacePlaquetteImage σ := by
    intro K σ e he
    obtain ⟨q,rfl⟩ := he
    let r : SurfacePlaquette σ := ⟨(q.1.1+(K,K,K),q.1.2),by
      simpa only [IsSurfacePlaquette,sosLocalitySpinShift,add_right_comm] using q.2⟩
    refine ⟨r,?_⟩
    change plaquetteEdge (q.1.1+(K,K,K)) q.1.2 = plaquetteEdge q.1.1 q.1.2
    rw [plaquetteEdge_translate]
    simp [diagProj,translateHex,← Prod.zero_eq_mk]
  refine Set.Subset.antisymm (hf K σ) ?_
  have hh := hf (-K) (sosLocalitySpinShift (K,K,K) σ)
  have he : sosLocalitySpinShift (-K,-K,-K) (sosLocalitySpinShift (K,K,K) σ) = σ := by
    funext c
    simp [sosLocalitySpinShift,Prod.add_def]
  rwa [he] at hh

/-- Translation of actual connected history atoms, with the complete
unordered two-stage decomposition retained. -/
def sosLocalityAtomShiftEquiv (v : Cube) :
    SosEnlargedBaseAtom φ hφ ≃
      SosEnlargedBaseAtom (sosLocalitySurfaceShift v φ)
        (sosLocalitySurfaceShift_monotone v φ hφ) :=
  (sosLocalityHistoryShiftEquiv v).subtypeEquiv (fun h =>
    (sosLocalityHistoryShift_graphIso v h).connected_iff)

/-- Atom translation preserves the actual source excess. -/
theorem sosLocalityAtomShiftEquiv_excess (v : Cube) (a : SosEnlargedBaseAtom φ hφ) :
    (sosLocalityAtomShiftEquiv v a).1.excess = a.1.excess :=
  sosLocalityHistoryShift_excess v a.1

/-- The unique base-component footprint of a translated atom is unchanged
on the quotient lozenge carrier. -/
theorem sosLocalityAtomShiftEquiv_footprint (K : ℤ) (a : SosEnlargedBaseAtom φ hφ) :
    sosBaseAtomFootprint (sosLocalityAtomShiftEquiv (K,K,K) a) = sosBaseAtomFootprint a := by
  let b := sosLocalityAtomShiftEquiv (K,K,K) a
  letI : Subsingleton (historyOverlapGraph b.1).ConnectedComponent :=
    b.2.preconnected.subsingleton_connectedComponent
  change sosStackCoverComponentPeriodicTiles b.1 (sosBaseAtomComponent b) = _
  have he : sosBaseAtomComponent b =
      (sosLocalityHistoryShift_graphIso (K,K,K) a.1).connectedComponentEquiv (sosBaseAtomComponent a) :=
    Subsingleton.elim _ _
  rw [he]
  exact sosLocalityHistoryShift_componentTiles K a.1 (sosBaseAtomComponent a)

/-- A common diagonal lift shift preserves the actual selected enlarged
pattern, including its deterministic low-excess witness. -/
theorem sosLocalityAtomShiftEquiv_pattern {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (K : ℤ)
    (a : SosEnlargedBaseAtom φ hφ) :
    sosBaseAtomPattern S (sosLocalityAtomShiftEquiv (K,K,K) a) = sosBaseAtomPattern S a := by
  let X := sosExpansion_singleEquiv a
  let Y := sosLocalitySingleHistoryShift (K,K,K) X
  let b := sosLocalityAtomShiftEquiv (K,K,K) a
  letI : Subsingleton (historyOverlapGraph b.1).ConnectedComponent :=
    b.2.preconnected.subsingleton_connectedComponent
  have hC : sosBaseAtomComponent b = Y.component := Subsingleton.elim _ _
  have hCa : sosBaseAtomComponent a = X.component := rfl
  change sosEnlargedComponentPattern S b.1 (sosBaseAtomComponent b) = _
  rw [hC]
  change sosEnlargedComponentPattern S Y.history Y.component =
    sosEnlargedComponentPattern S X.history X.component
  have hT : sosStackCoverComponentPeriodicTiles Y.history Y.component =
      sosStackCoverComponentPeriodicTiles X.history X.component :=
    sosLocalityHistoryShift_componentTiles K X.history X.component
  have hE : sosComponentTotalExcess Y.history Y.component =
      sosComponentTotalExcess X.history X.component := by
    rw [← sosSingleComponentHistory_excess_eq_component Y,
      ← sosSingleComponentHistory_excess_eq_component X]
    exact sosLocalityHistoryShift_excess (K,K,K) X.history
  by_cases hx : ((sosStackCoverComponentPeriodicTiles X.history X.component).card : ℝ) /
      Real.sqrt β ≤ sosComponentTotalExcess X.history X.component
  · have hy : ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) /
        Real.sqrt β ≤ sosComponentTotalExcess Y.history Y.component := by rwa [hT,hE]
    simpa only [sosEnlargedComponentPattern,dif_pos hx,dif_pos hy] using hT
  · have hy : sosComponentTotalExcess Y.history Y.component <
        ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) / Real.sqrt β := by
      rw [hT,hE]
      exact lt_of_not_ge hx
    have wx := sosEnlargedComponentPattern_isWitness_of_lowExcess S X.history X.component (lt_of_not_ge hx)
    have wy := sosEnlargedComponentPattern_isWitness_of_lowExcess S Y.history Y.component hy
    let p := sosStackCoverComponentPeriodicPieces X.history X.component
    let q := sosStackCoverComponentPeriodicPieces Y.history Y.component
    let e := sosLocality_pieceShiftEquiv (K,K,K) X
    have htiling : surfacePlaquetteImage (sosLocalitySurfaceShift (K,K,K) φ).1 =
        surfacePlaquetteImage φ.1 := sosLocalitySpinShift_surfaceImage_diagonal K φ.1
    apply Finset.coe_injective
    rw [wx.construction,wy.construction,hT,htiling]
    symm
    apply sosSmallLocality_periodicWitness_eq_of_projectedSlices
      (physicalFootprintReference φ hφ) _ p q e _ _ S.historyLength_gt_one
    · intro i J hi
      exact ⟨sosStackCoverActualPieceRow_subset X.history X.component i J hi,
        sosStackCoverActualPieceRow_injective X.history X.component i J hi⟩
    · intro i J hi
      have hsub := sosStackCoverActualPieceRow_subset Y.history Y.component i J hi
      rw [htiling] at hsub
      exact ⟨hsub,sosStackCoverActualPieceRow_injective Y.history Y.component i J hi⟩
    · intro i
      exact (sosLocality_pieceShiftEquiv_image K X i).symm

end
end TiltedIsing.Impl.Sos
end
