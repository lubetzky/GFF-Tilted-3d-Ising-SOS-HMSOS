-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasShortRowTransport
public import TiltedIsing.Impl.Sos.SmallLocalityTubeIntrinsic

/-! # Row-tube comparison between references -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance rowTubeTransportTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Equal projected row tiles give equal projected tubes across two references,
provided the first tube lies in a pattern common to both references. -/
theorem interfaceProjectedTube_eq_of_commonPattern_and_rowTiles
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (J K : StraightRow) (R : ℝ)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage ψ.spin)
    (hK : (K.tiles : Set _) ⊆ surfacePlaquetteImage ψ.spin)
    (hJK : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) =
      projectedPieceTiles n Θ₁ Θ₂ (Sum.inr K))
    (hcl : projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R ⊆ (P : Set _)) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R =
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin) K R := by
  have hreference := projectedTube_eq_of_subset_commonPattern φ ψ P hPφ hPψ J R hcl
  have htiles : J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) =
      K.tiles.image (projectPeriodicTile n Θ₁ Θ₂) := by simpa only [projectedPieceTiles] using hJK
  exact hreference.symm.trans
    (sosSmallLocality_projectedTube_eq_of_tileImage_eq ψ J K R hJ hK htiles)

/-- A row of one reference is also a row of the other when its quotient
    tiles are contained in a common reference pattern. -/
theorem interfaceRow_tiles_subset_other_of_commonPattern
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (J : StraightRow) (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin)
    (hJP : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) ⊆ P) :
    (J.tiles : Set _) ⊆ surfacePlaquetteImage ψ.spin := by
  intro e he
  have heφ := hJ he
  have hp : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := hJP (by
    change projectPeriodicTile n Θ₁ Θ₂ e ∈ J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩)
  exact periodicReference_surface_of_projected ψ e
    ((monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.1 e heφ)
    (surfacePlaquetteImage_black_white φ.spin heφ).1 (hPψ hp)

end
end TiltedIsing.Impl.Interface
