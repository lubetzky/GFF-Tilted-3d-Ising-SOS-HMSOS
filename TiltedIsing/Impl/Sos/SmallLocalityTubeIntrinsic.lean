-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityWitnessTransport
public import TiltedIsing.Impl.RG.PeriodicLocalityTubePeriods

/-! # Projected tubes depend on the quotient row tiles

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Different choices of a planar representative of one
periodic incidence row give the same projected open-core tube. This also
covers a row crossing the edge of a chosen period cell.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance tubeIntrinsicTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Two reference tiles with the same quotient tile differ by a physical period. -/
theorem sosSmallLocality_referenceTiles_sameOrbit {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (e f : HexVertex × HexVertex)
    (he : e ∈ surfacePlaquetteImage φ.spin) (hf : f ∈ surfacePlaquetteImage φ.spin)
    (hp : projectPeriodicTile n Θ₁ Θ₂ e = projectPeriodicTile n Θ₁ Θ₂ f) :
    ∃ p : HexCoord, e = translatedEdge (diagonalPeriods n Θ₁ Θ₂ p) f := by
  obtain ⟨q, rfl⟩ := he
  obtain ⟨r, rfl⟩ := hf
  obtain ⟨γ, hγ, hcoord, hnormal⟩ := (φ.projectFace_eq_iff q r).mp hp
  obtain ⟨p, rfl⟩ := hγ
  refine ⟨p, ?_⟩
  change plaquetteEdge q.1.1 q.1.2 =
    translatedEdge (diagonalPeriods n Θ₁ Θ₂ p) (plaquetteEdge r.1.1 r.1.2)
  rw [hcoord, hnormal, plaquetteEdge_translate]
  rfl

/-- The projected tube of a row depends only on its quotient tiles. One can translate each
ball-core witness separately; the argument does not require one common lift of the whole row. -/
theorem sosSmallLocality_projectedTube_eq_of_tileImage_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (J K : StraightRow) (R : ℝ)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin)
    (hK : (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin)
    (hJK : J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) =
      K.tiles.image (projectPeriodicTile n Θ₁ Θ₂)) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R =
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) K R := by
  suffices hs : ∀ J K : StraightRow,
      (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin →
      (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin →
      J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) ⊆
        K.tiles.image (projectPeriodicTile n Θ₁ Θ₂) →
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J R ⊆
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) K R from
    Set.Subset.antisymm (hs J K hJ hK hJK.le) (hs K J hK hJ hJK.ge)
  intro J K hJ hK hJK t ht
  obtain ⟨e, he, rfl⟩ := ht
  obtain ⟨heφ, x, hxe, hxA⟩ :=
    (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen J R) e).mp he
  obtain ⟨center, ⟨a, ha, hcenter⟩, hball⟩ := hxA
  subst center
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp
    (hJK (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  obtain ⟨p, hp⟩ := sosSmallLocality_referenceTiles_sameOrbit φ b a (hK hb) (hJ ha) hba
  let δ := diagonalPeriods n Θ₁ Θ₂ p
  have heperiod := periodicReference_tile_period φ p e heφ
  refine ⟨translatedEdge δ e, ?_, heperiod.2⟩
  apply (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen K R) _).mpr
  refine ⟨heperiod.1, x + realHex δ,
    (lozengeRegion_translate_mem δ e x).mpr hxe, ?_⟩
  change ∃ c ∈ lozengeCenter '' (K.tiles : Set _),
    x + realHex δ ∈ triangularBall c R
  refine ⟨lozengeCenter b, ⟨b, hb, rfl⟩, ?_⟩
  rw [hp, lozengeCenter_translate]
  exact (triangularBall_translate_mem δ x (lozengeCenter a) R).mpr hball

end
end TiltedIsing.Impl.Sos
end
