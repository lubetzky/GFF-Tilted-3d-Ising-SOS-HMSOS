-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityWindowHistoryEquiv
public import TiltedIsing.Impl.Sos.MixedEnvelopesExpansionNode

/-! # Transport of actual base atoms in a common physical window

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The connected-history subtype and the single-component
presentation carry precisely the same atoms. Restricting their explicit
equivalence to a common window preserves the physical footprint, the
quotient footprint, the excess, and the deterministic selected pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance atomTransportTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}

/-- The full physical footprint of an actual connected base atom. -/
def sosBaseAtomPhysicalFootprint (a : SosEnlargedBaseAtom φ hφ) :
    Set OrientedReferenceFace :=
  sosSingleComponentFootprint (sosExpansion_singleEquiv a)

/-- An atom in a physical window, with no ordering or extra host label. -/
abbrev SosWindowBaseAtom (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (A : Set OrientedReferenceFace) :=
  {a : SosEnlargedBaseAtom φ hφ // sosBaseAtomPhysicalFootprint a ⊆ A}

/-- Restrict the canonical single-component presentation to the window. -/
def sosSmallLocality_atomWindowPresentation (A : Set OrientedReferenceFace) :
    SosWindowBaseAtom φ hφ A ≃
      {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ // sosSingleComponentFootprint X ⊆ A} where
  toFun a := ⟨sosExpansion_singleEquiv a.1, a.2⟩
  invFun X := ⟨sosExpansion_singleEquiv.symm X.1, by
    change sosSingleComponentFootprint
      (sosExpansion_singleEquiv (sosExpansion_singleEquiv.symm X.1)) ⊆ A
    rw [Equiv.apply_symm_apply]
    exact X.2⟩
  left_inv a := Subtype.ext (sosExpansion_singleEquiv.symm_apply_apply a.1)
  right_inv X := Subtype.ext (sosExpansion_singleEquiv.apply_symm_apply X.1)

/-- Explicit transport of all actual base atoms in a common physical window. -/
def sosSmallLocality_atomWindowEquiv (A : Set OrientedReferenceFace)
    (hAφ : A ⊆ orientedReferenceFaces φ.1) (hAψ : A ⊆ orientedReferenceFaces ψ.1) :
    SosWindowBaseAtom φ hφ A ≃ SosWindowBaseAtom ψ hψ A :=
  (sosSmallLocality_atomWindowPresentation A).trans
    ((sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ).trans
      (sosSmallLocality_atomWindowPresentation A).symm)

variable (A : Set OrientedReferenceFace)
  (hAφ : A ⊆ orientedReferenceFaces φ.1) (hAψ : A ⊆ orientedReferenceFaces ψ.1)

/-- The atom transport preserves its entire physical carried footprint. -/
theorem sosSmallLocality_atomWindowEquiv_physicalFootprint (a : SosWindowBaseAtom φ hφ A) :
    sosBaseAtomPhysicalFootprint
      (sosSmallLocality_atomWindowEquiv (hφ := hφ) (hψ := hψ) A hAφ hAψ a).1 =
        sosBaseAtomPhysicalFootprint a.1 := by
  change sosSingleComponentFootprint
      (sosExpansion_singleEquiv (sosExpansion_singleEquiv.symm
        (sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ
          ⟨sosExpansion_singleEquiv a.1, a.2⟩).1)) = _
  rw [Equiv.apply_symm_apply]
  exact sosSmallLocality_singleWindowEquiv_footprint A hAφ hAψ _

/-- The transport keeps the exact quotient footprint, with period identifications. -/
theorem sosSmallLocality_atomWindowEquiv_footprint (a : SosWindowBaseAtom φ hφ A) :
    sosBaseAtomFootprint (sosSmallLocality_atomWindowEquiv (hφ := hφ) (hψ := hψ) A hAφ hAψ a).1 =
      sosBaseAtomFootprint a.1 := by
  apply Finset.coe_injective
  rw [sosBaseAtomFootprint, sosSmallLocality_componentTiles_eq_faces,
    sosBaseAtomFootprint, sosSmallLocality_componentTiles_eq_faces]
  exact congrArg (Set.image (sosLocalityFacePeriodicTile n Θ₁ Θ₂))
    (sosSmallLocality_atomWindowEquiv_physicalFootprint (hφ := hφ) (hψ := hψ) A hAφ hAψ a)

/-- The actual energy in the source Boltzmann weight is unchanged. -/
theorem sosSmallLocality_atomWindowEquiv_excess (a : SosWindowBaseAtom φ hφ A) :
    (sosSmallLocality_atomWindowEquiv (hφ := hφ) (hψ := hψ) A hAφ hAψ a).1.1.excess = a.1.1.excess := by
  exact sosSmallLocality_singleWindowEquiv_excess A hAφ hAψ
    ⟨sosExpansion_singleEquiv a.1, a.2⟩

/-- On candidates whose selected patterns lie in the common pattern, transport
preserves the selected pattern itself, including the low-excess witness. -/
theorem sosSmallLocality_atomWindowEquiv_pattern {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hL : 1 < historyLength β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (a : SosWindowBaseAtom φ hφ A)
    (ha : (sosBaseAtomPattern S a.1 : Set (PeriodicTile n Θ₁ Θ₂)) ⊆ (P : Set (PeriodicTile n Θ₁ Θ₂))) :
    sosBaseAtomPattern S (sosSmallLocality_atomWindowEquiv (hφ := hφ) (hψ := hψ) A hAφ hAψ a).1 =
      sosBaseAtomPattern S a.1 := by
  have hp := sosSmallLocality_singleWindowEquiv_pattern (hφ := hφ) (hψ := hψ) A hAφ hAψ S hL P hPφ hPψ
    ⟨sosExpansion_singleEquiv a.1, a.2⟩ ha
  let b := sosSmallLocality_atomWindowEquiv (hφ := hφ) (hψ := hψ) A hAφ hAψ a
  letI : Subsingleton (historyOverlapGraph b.1.1).ConnectedComponent :=
    b.1.2.preconnected.subsingleton_connectedComponent
  change sosEnlargedComponentPattern S b.1.1 (sosBaseAtomComponent b.1) = _
  calc
    _ = sosEnlargedComponentPattern S b.1.1
        (sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ
          ⟨sosExpansion_singleEquiv a.1, a.2⟩).1.component :=
      congrArg (sosEnlargedComponentPattern S b.1.1) (Subsingleton.elim _ _)
    _ = _ := hp.symm

end
end TiltedIsing.Impl.Sos
end
