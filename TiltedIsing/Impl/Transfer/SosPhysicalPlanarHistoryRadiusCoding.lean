-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryObservation
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryAnchor
public import TiltedIsing.Impl.Transfer.SosPhysicalComponentTailStatement
import TiltedIsing.Impl.Sos.PlanarHistoryTranslationEquiv

/-! # Common-radius coding on the actual SOS atom space

For large periods in a compact slope range, a chart is chosen from
the reference tiling before the complete history is sampled. The
marked finite history at a retained tile is expressed at its normal dot.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A finite planar chart implementing the precise quotient radius cutoff.
The embedding and box proofs are auxiliary to the resulting observations. -/
structure SosPhysicalRadiusHistoryChart {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (β ρ : ℝ) (center : DiagonalPoint) where
  tiles : Finset (HexVertex × HexVertex)
  lower : Fin 3 → ℤ
  upper : Fin 3 → ℤ
  geometry : PlanarHistoryBoxCopyGeometry n a b lower upper
  inReference : (tiles : Set _) ⊆ surfacePlaquetteImage φ.val
  projects : tiles.image (projectPeriodicTile n a b) =
    sosReferenceRadiusTiles φ (flatTorusProjection n a b center) ρ
  bounded : ∀ e ∈ tiles, periodDistance true (triangleCenter e.1) center ≤ ρ+1 ∧
    periodDistance true (triangleCenter e.2) center ≤ ρ+1
  box : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val | SosFinitePlanarHistory.faceTile q ∈ tiles},
    ∀ j : Fin 3, lower j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ upper j
  large : 6 * (ρ+1+historyRadius β+10) < (n : ℝ)

/-- At a fixed cutoff, a single period threshold works for every actual
reference in the compact slope range. -/
theorem sosPhysicalRadiusHistoryChart_eventually (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ N : ℕ, ∀ n a b : ℕ+, N ≤ (n : ℕ) →
      ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
      ∀ (φ : PeriodicTorusSurface n a b) (_hφ : IsMonotoneSurface φ.val)
        (center : DiagonalPoint), Nonempty (SosPhysicalRadiusHistoryChart φ β ρ center) := by
  obtain ⟨N, hN⟩ := sosPhysicalRestrictedRadius_commonChart K hK β ρ hρ
  refine ⟨N, fun n a b hn hs φ hφ center => ?_⟩
  obtain ⟨Ω, L, U, G, hΩ, hproj, hb, hbox, ht, _⟩ := hN n a b hn hs φ hφ center
  exact ⟨⟨Ω, L, U, G, hΩ, hproj, hb, hbox, ht⟩⟩

/-- The chart margin includes injectivity on the tile window. -/
theorem SosPhysicalRadiusHistoryChart.tileMargin {n a b : ℕ+} {β ρ : ℝ}
    {φ : PeriodicTorusSurface n a b} {center : DiagonalPoint}
    (C : SosPhysicalRadiusHistoryChart φ β ρ center) :
    6 * (ρ+1+1) < (n : ℝ) := by
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  linarith [C.large]

/-- The code of the complete local history on an actual diagonal atom,
using the chart of that atom's reference. -/
def sosPhysicalRadiusHistoryDecoration {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (charts : ∀ M : RootingVolumeTorusTiling n a b,
      SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β ρ center)
    (A : Finset (QuotientHexVertex (diagonalLattice n a b))) :
    SosPhysicalDiagonalHistory n a b → SosPlanarHistoryObservation :=
  fun p =>
    let C := charts p.1
    sosPhysicalCompleteHistoryObservation B (sosPhysicalImageReference p.1)
      (sosPhysicalImageReference_monotone p.1) C.tiles C.inReference center (ρ+1)
      C.tileMargin C.bounded C.geometry C.box C.large A p.2

/-- Read the components incident to a retained tile and normalize their
common diagonal height using the tile's unique actual normal dot. -/
def sosPlanarHistoryCodesAtTile {φ : PlanarFootprintReference} (t : φ.tiling)
    (F : Finset SosPlanarHistoryCode) : Finset SosPlanarHistoryCode :=
  (F.filter (fun d => t.val ∈ d.pattern)).image
    (fun d => d.diagonalShift (φ.face t).val.1.2.2)

/-- At a retained tile the postprocessing acts on each intrinsic history
by exactly the marked-tile code used transport. -/
theorem sosPlanarHistoryCodesAtTile_image {φ : PlanarFootprintReference} {β : ℝ}
    (t : φ.tiling)
    (F : Finset (Σ P : Finset (HexVertex × HexVertex), SosPlanarContributingHistory φ β P)) :
    sosPlanarHistoryCodesAtTile t (F.image (fun d => sosPlanarHistoryCode d.1 d.2.val)) =
      (F.filter (fun d => t.val ∈ d.1)).image
        (fun d => sosPlanarHistoryCodeAtTile d.1 d.2.val t) := by
  ext d
  simp only [sosPlanarHistoryCodesAtTile, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨⟨h, hF, rfl⟩, hp⟩, rfl⟩
    exact ⟨h, ⟨hF, hp⟩, rfl⟩
  · rintro ⟨h, ⟨hF, hp⟩, rfl⟩
    exact ⟨sosPlanarHistoryCode h.1 h.2.val, ⟨⟨h, hF, rfl⟩, hp⟩, rfl⟩

/-- Two cutoffs containing the same enlarged pattern lift a retained
periodic history to the same complete planar history. Either confinement
box contains all changes of either lift, so it suffices to compare in
their intersection. -/
theorem sosPlanarContributingHistories_eq_of_boxCopies {n a b : ℕ+} {β : ℝ}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    {L₁ U₁ L₂ U₂ : Fin 3 → ℤ}
    (G₁ : PlanarHistoryBoxCopyGeometry n a b L₁ U₁)
    (G₂ : PlanarHistoryBoxCopyGeometry n a b L₂ U₂)
    (hbox₁ : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L₁ j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U₁ j)
    (hbox₂ : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val | SosFinitePlanarHistory.faceTile q ∈ Q},
      ∀ j : Fin 3, L₂ j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U₂ j)
    (p₁ p₂ : SosPlanarContributingHistory (planarHistory_reference φ hφ) β Q)
    (hcopy :
      (G₁.historyEquiv φ hφ ((planarHistory_contributingBoxEquiv
        (planarHistory_reference φ hφ) β hR Q L₁ U₁ hbox₁) p₁).val).val =
      (G₂.historyEquiv φ hφ ((planarHistory_contributingBoxEquiv
        (planarHistory_reference φ hφ) β hR Q L₂ U₂ hbox₂) p₂).val).val) :
    p₁ = p₂ := by
  let ψ := planarHistory_reference φ hφ
  let W₁ := planarHistory_boxWindow L₁ U₁
  let W₂ := planarHistory_boxWindow L₂ U₂
  let e₁ := planarHistory_contributingBoxEquiv ψ β hR Q L₁ U₁ hbox₁
  let e₂ := planarHistory_contributingBoxEquiv ψ β hR Q L₂ U₂ hbox₂
  have hout (p : SosPlanarContributingHistory ψ β Q) (c : Cube)
      (hc : ¬ (c ∈ W₁ ∧ c ∈ W₂)) :
      p.val.intermediate.val c = ψ.spin c ∧ p.val.finalState.val c = ψ.spin c := by
    have h := p.val.outside_modificationWindow c
      (fun hp => hc ⟨(e₁ p).val.property hp, (e₂ p).val.property hp⟩)
    exact ⟨h.1, h.2.1⟩
  have hs (c : Cube) :
      p₁.val.intermediate.val c = p₂.val.intermediate.val c ∧
      p₁.val.finalState.val c = p₂.val.finalState.val c := by
    by_cases hc : c ∈ W₁ ∧ c ∈ W₂
    · obtain ⟨h₁, h₁'⟩ := sosBoxedPhysicalHistory_spins φ hφ G₁ (e₁ p₁).val
        G₁.neighborWindow G₁.window_subset G₁.physical_injective c (G₁.window_subset hc.1)
      obtain ⟨h₂, h₂'⟩ := sosBoxedPhysicalHistory_spins φ hφ G₂ (e₂ p₂).val
        G₂.neighborWindow G₂.window_subset G₂.physical_injective c (G₂.window_subset hc.2)
      have hH := congrArg (fun q : twoStepHistory n a b φ hφ => q.intermediate c) hcopy
      have hS := congrArg (fun q : twoStepHistory n a b φ hφ => q.finalSurface c) hcopy
      exact ⟨h₁.symm.trans (hH.trans h₂), h₁'.symm.trans (hS.trans h₂')⟩
    · obtain ⟨hH, hS⟩ := hout p₁ c hc
      obtain ⟨hH', hS'⟩ := hout p₂ c hc
      exact ⟨hH.trans hH'.symm, hS.trans hS'.symm⟩
  exact Subtype.ext (planarHistory_eq_of_states p₁.val p₂.val (funext fun c => (hs c).1)
    (funext fun c => (hs c).2))

end
end TiltedIsing.Impl.Transfer
end
