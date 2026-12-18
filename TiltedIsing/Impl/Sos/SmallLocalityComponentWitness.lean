-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySliceImages
public import TiltedIsing.Impl.Sos.MixedEnvelopesThinNode

/-! # The actual selected witness under reference change

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual slice-index equivalence identifies quotient
encodings. Intrinsic projected tubes remove the choices of planar row
representatives, and the common-pattern closure theorem removes the
ambient reference. The high/low threshold retains the allocated excess.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance componentWitnessTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
  (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) (F : Set OrientedReferenceFace)
  (hfoot : sosSingleComponentFootprint X = F) (hψF : F ⊆ orientedReferenceFaces ψ.1)

/-- The actual transported component has the same quotient base-footprint tiles. -/
theorem sosSmallLocality_actualComponentTiles_eq :
    sosStackCoverComponentPeriodicTiles X.history X.component =
      sosStackCoverComponentPeriodicTiles
        (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X F hfoot hψF).history
        (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X F hfoot hψF).component := by
  apply Finset.coe_injective
  rw [sosSmallLocality_componentTiles_eq_faces, sosSmallLocality_componentTiles_eq_faces]
  change sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' sosSingleComponentFootprint X =
    sosLocalityFacePeriodicTile n Θ₁ Θ₂ '' sosSingleComponentFootprint
      (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X F hfoot hψF)
  rw [hfoot, sosPositiveLocality_componentHistoryTransport_footprint]

include hψ in
/-- Each actual selected row whose quotient tiles belong to a common pattern is also a row
of the other reference. This does not require choosing its planar lift again. -/
theorem sosSmallLocality_row_in_reference_of_projectedWindow
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (J : StraightRow) (hJ : J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) ⊆ P) :
    (J.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 := by
  intro a ha
  have haP := hJ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  apply periodicReference_surface_of_projected (physicalFootprintReference ψ hψ) _
    (J.tile_adj k).1 rfl
  exact hPψ haP

/-- The actual selected component pattern is invariant under the proved reference-change
transport whenever its enclosing quotient pattern is common to the two references. This
uses no assumed slice or witness correspondence (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem sosSmallLocality_actualComponentPattern_eq {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hL : 1 < historyLength β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hQ : (sosEnlargedComponentPattern S X.history X.component : Set _) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂))) :
    sosEnlargedComponentPattern S X.history X.component =
      sosEnlargedComponentPattern S
        (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X F hfoot hψF).history
        (sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X F hfoot hψF).component := by
  let Y := sosPositiveLocality_componentHistoryTransport (hφ := hφ) (hψ := hψ) X F hfoot hψF
  have hT := sosSmallLocality_actualComponentTiles_eq (hψ := hψ) X F hfoot hψF
  have hE : sosComponentTotalExcess X.history X.component =
      sosComponentTotalExcess Y.history Y.component := by
    rw [← sosSingleComponentHistory_excess_eq_component X,
      ← sosSingleComponentHistory_excess_eq_component Y]
    exact (sosPositiveLocality_componentHistoryTransport_excess
      (hφ := hφ) (hψ := hψ) X F hfoot hψF).symm
  change sosEnlargedComponentPattern S X.history X.component =
    sosEnlargedComponentPattern S Y.history Y.component
  change sosStackCoverComponentPeriodicTiles X.history X.component =
    sosStackCoverComponentPeriodicTiles Y.history Y.component at hT
  by_cases hh : ((sosStackCoverComponentPeriodicTiles X.history X.component).card : ℝ) /
      Real.sqrt β ≤ sosComponentTotalExcess X.history X.component
  · have hk : ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) /
        Real.sqrt β ≤ sosComponentTotalExcess Y.history Y.component := by rwa [← hT, ← hE]
    simpa only [sosEnlargedComponentPattern, dif_pos hh, dif_pos hk] using hT
  · have hk : sosComponentTotalExcess Y.history Y.component <
        ((sosStackCoverComponentPeriodicTiles Y.history Y.component).card : ℝ) / Real.sqrt β := by
      rw [← hT, ← hE]
      exact lt_of_not_ge hh
    have hx := sosEnlargedComponentPattern_isWitness_of_lowExcess S X.history X.component (lt_of_not_ge hh)
    have hy := sosEnlargedComponentPattern_isWitness_of_lowExcess S Y.history Y.component hk
    let p := sosStackCoverComponentPeriodicPieces X.history X.component
    let q := sosStackCoverComponentPeriodicPieces Y.history Y.component
    let e := sosSmallLocality_actualPieceEquiv (hψ := hψ) X F hfoot hψF
    have hslice : ∀ i, projectedPieceTiles n Θ₁ Θ₂ (p i) =
        projectedPieceTiles n Θ₁ Θ₂ (q (e i)) :=
      sosSmallLocality_actualPieceEquiv_image (hψ := hψ) X F hfoot hψF
    have hbase (i) : projectedPieceTiles n Θ₁ Θ₂ (p i) ⊆ P := by
      intro t ht
      apply hQ
      apply hx.contains
      rw [sosStackCoverComponentPeriodicTiles, sosStackCover_componentTiles_eq_chosenPieces]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩
    have hpψ (i J) (hi : p i = Sum.inr J) :
        (J.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
      refine ⟨sosSmallLocality_row_in_reference_of_projectedWindow (hψ := hψ) P hPψ J ?_, ?_⟩
      · have hiP := hbase i
        rw [hi] at hiP
        exact hiP
      · exact sosStackCoverActualPieceRow_injective X.history X.component i J hi
    have hqψ (j K) (hj : q j = Sum.inr K) :
        (K.tiles : Set _) ⊆ surfacePlaquetteImage ψ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (K.tiles : Set _) :=
      ⟨sosStackCoverActualPieceRow_subset Y.history Y.component j K hj,
        sosStackCoverActualPieceRow_injective Y.history Y.component j K hj⟩
    apply Finset.coe_injective
    rw [hx.construction, hy.construction, ← hT]
    have hcl := hQ
    rw [hx.construction] at hcl
    calc
      _ = periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage ψ.1)
          (sosStackCoverComponentPeriodicTiles X.history X.component) p (historyLength β) (historyRadius β) :=
        (sosSmallLocality_periodicEnlargement_ambient
          (physicalFootprintReference φ hφ) (physicalFootprintReference ψ hψ)
          P _ hPφ hPψ p _ _ hcl).symm
      _ = _ := sosSmallLocality_periodicWitness_eq_of_projectedSlices
        (physicalFootprintReference ψ hψ) _ p q e _ _ hL hpψ hqψ hslice

end
end TiltedIsing.Impl.Sos
end
