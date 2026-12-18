-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesIsolation

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance atomCarrierTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A base history atom is an actual nonempty connected history, with no arbitrary host
history retained as an additional label (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
abbrev SosEnlargedBaseAtom (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :=
  {h : twoStepHistory n Θ₁ Θ₂ φ hφ // (historyOverlapGraph h).Connected}

/-- The sole base component of an atom. -/
def sosBaseAtomComponent (a : SosEnlargedBaseAtom φ hφ) :
    (historyOverlapGraph a.1).ConnectedComponent :=
  (sosGrouping_componentOfConnected a.1 a.2).component

/-- The source base footprint of an atom in the periodic lozenge carrier. -/
def sosBaseAtomFootprint (a : SosEnlargedBaseAtom φ hφ) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  sosStackCoverComponentPeriodicTiles a.1 (sosBaseAtomComponent a)

/-- The selected source pattern of an atom, at the fixed enlarged-expansion scales. -/
def sosBaseAtomPattern {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (a : SosEnlargedBaseAtom φ hφ) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  sosEnlargedComponentPattern S a.1 (sosBaseAtomComponent a)

/-- Reference dots/arrows and actual periodic component lozenges encode the same footprint. -/
theorem sosComponentPeriodicTiles_eq_image (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    (sosStackCoverComponentPeriodicTiles h C : Set _) =
      sosExpansionPeriodicTile '' sosGrouping_componentFootprint h C := by
  rw [sosGrouping_componentFootprint_eq_physical]
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  ext q
  constructor
  · intro hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, r, hr, hrx⟩ := Finset.mem_filter.mp hx
    exact ⟨e.symm x, ⟨x, ⟨r, hr, hrx.symm⟩, rfl⟩, by
      change sosStackCoverTileToPeriodicTile (e (e.symm x)) = _
      exact congrArg (fun x : SosStackCoverTile n Θ₁ Θ₂ φ =>
        sosStackCoverTileToPeriodicTile (hφ := hφ) x) (e.apply_symm_apply x)⟩
  · rintro ⟨p, ⟨x, ⟨r, hr, hrx⟩, hxp⟩, hpq⟩
    subst p
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hrx.symm⟩, ?_⟩
    exact (congrArg sosStackCoverTileToPeriodicTile (e.apply_symm_apply x)).symm.trans hpq

/-- Nonempty atoms have nonempty base footprints and therefore nonempty selected patterns. -/
theorem sosBaseAtomFootprint_nonempty (a : SosEnlargedBaseAtom φ hφ) :
    (sosBaseAtomFootprint a).Nonempty := by
  obtain ⟨p, hp⟩ := sosGrouping_componentFootprint_nonempty a.1 (sosBaseAtomComponent a)
  refine ⟨sosExpansionPeriodicTile p, ?_⟩
  change sosExpansionPeriodicTile p ∈ (sosStackCoverComponentPeriodicTiles a.1 (sosBaseAtomComponent a) : Set _)
  rw [sosComponentPeriodicTiles_eq_image]
  exact ⟨p, hp, rfl⟩

/-- Periodic base-footprint disjointness is exactly the footprint independence needed for
insertion into the source history, with no lost period identifications. -/
theorem sosBaseAtomFootprint_disjoint_iff (a b : SosEnlargedBaseAtom φ hφ) :
    Disjoint (sosBaseAtomFootprint a) (sosBaseAtomFootprint b) ↔
      Disjoint (sosExpansionHistoryFootprint a.1) (sosExpansionHistoryFootprint b.1) := by
  have ha : sosGrouping_componentFootprint a.1 (sosBaseAtomComponent a) =
      sosExpansionHistoryFootprint a.1 := sosGrouping_componentOfConnected_footprint a.1 a.2
  have hb : sosGrouping_componentFootprint b.1 (sosBaseAtomComponent b) =
      sosExpansionHistoryFootprint b.1 := sosGrouping_componentOfConnected_footprint b.1 b.2
  rw [← Finset.disjoint_coe, sosBaseAtomFootprint, sosBaseAtomFootprint,
    sosComponentPeriodicTiles_eq_image, sosComponentPeriodicTiles_eq_image, ha, hb]
  exact Set.disjoint_image_iff sosExpansionPeriodicTile_injective

/-- Isolating a base component gives an atom with exactly its original selected pattern. -/
def sosEnlargedComponentAtom (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : SosEnlargedBaseAtom φ hφ :=
  ⟨sosSelectedTwoStepHistory h (fun D => D = C), sosGrouping_singleComponent_connected h C⟩

theorem sosEnlargedComponentAtom_pattern {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph h).ConnectedComponent) :
    sosBaseAtomPattern S (sosEnlargedComponentAtom h C) = sosEnlargedComponentPattern S h C :=
  sosEnlargedComponentPattern_isolation S h C

end
end TiltedIsing.Impl.Sos
end
