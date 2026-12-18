-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryNested
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLocalKernel

/-! # Consistent complete-component codes in SOS windows

The height origin of each code is fixed by a tile of its own component.
This removes the diagonal height of the auxiliary chart used to lift
the finite history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section

/-- The failure observation of a list that escapes a chart. -/
def SosPlanarHistoryObservation.failed : SosPlanarHistoryObservation := none

/-- Normalize at a tile chosen from the component pattern itself. -/
def SosPlanarHistoryCode.normalize (φ : PlanarFootprintReference)
    (d : SosPlanarHistoryCode) : SosPlanarHistoryCode :=
  if h : ∃ t ∈ d.pattern, True then
    if ht : h.choose ∈ φ.tiling then
      d.diagonalShift (φ.face ⟨h.choose, ht⟩).val.1.2.2
    else d
  else d

/-- Normalizing preserves the entire enlarged pattern, including its
absolute triangle coordinates. -/
theorem SosPlanarHistoryCode.normalize_pattern (φ : PlanarFootprintReference)
    (d : SosPlanarHistoryCode) : (d.normalize φ).pattern = d.pattern := by
  unfold SosPlanarHistoryCode.normalize
  split <;> try rfl
  split <;> rfl

/-- The normalized code of a complete component is preserved by the
 reference transport. -/
theorem sosPlanarHistoryCode_normalize_transport
    (φ ψ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hc : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (d : SosPlanarContributingHistory φ β P) :
    (sosPlanarHistoryCode P
      (planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR P hφ hψ hc d).val).normalize ψ =
      (sosPlanarHistoryCode P d.val).normalize φ := by
  have hp : ∃ t ∈ P, True := by
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    obtain ⟨e, he, _⟩ := (mem_triangleSupport_iff P x).mp hx
    exact ⟨e, he, trivial⟩
  unfold SosPlanarHistoryCode.normalize
  change (if h : ∃ t ∈ P, True then
      if ht : h.choose ∈ ψ.tiling then _ else _ else _) =
    (if h : ∃ t ∈ P, True then
      if ht : h.choose ∈ φ.tiling then _ else _ else _)
  rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left (hψ hp.choose_spec.1), dite_eq_left (hφ hp.choose_spec.1)]
  exact sosPlanarHistoryCodeAtTile_contributingReferenceEquiv φ ψ β hR P hφ hψ hc d
    hp.choose hp.choose_spec.1

/-- Apply that normalization to each complete component of a coded list. -/
def sosNormalizePlanarHistoryObservation (φ : PlanarFootprintReference)
    (L : SosPlanarHistoryObservation) : SosPlanarHistoryObservation :=
  Option.map (fun F => F.image (SosPlanarHistoryCode.normalize φ)) L

/-- Restrict a successful code by triangle incidence. A failed lift
carries no information about its subwindows. -/
def sosRestrictPlanarHistoryObservation (A : Finset HexVertex)
    (L : SosPlanarHistoryObservation) : SosPlanarHistoryObservation :=
  Option.map (sosRestrictPlanarHistoryCodes A) L

theorem sosRestrictPlanarHistoryObservation_nested {A W : Finset HexVertex}
    (hAW : A ⊆ W) (L : SosPlanarHistoryObservation) :
    sosRestrictPlanarHistoryObservation A (sosRestrictPlanarHistoryObservation W L) =
      sosRestrictPlanarHistoryObservation A L := by
  change Option (Finset SosPlanarHistoryCode) at L
  cases L with
  | none => rfl
  | some L =>
    exact congrArg SosPlanarHistoryObservation.ofCodes (sosRestrictPlanarHistoryCodes_nested hAW L)

/-- Normalization commutes with restriction to any triangle window. -/
theorem sosNormalizePlanarHistoryObservation_restrict (φ : PlanarFootprintReference)
    (A : Finset HexVertex) (L : SosPlanarHistoryObservation) :
    sosNormalizePlanarHistoryObservation φ (sosRestrictPlanarHistoryObservation A L) =
      sosRestrictPlanarHistoryObservation A (sosNormalizePlanarHistoryObservation φ L) := by
  change Option (Finset SosPlanarHistoryCode) at L
  cases L with
  | none => rfl
  | some F =>
    apply congrArg SosPlanarHistoryObservation.ofCodes
    ext d
    simp only [sosRestrictPlanarHistoryCodes, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, ht⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, by simpa only [SosPlanarHistoryCode.normalize_pattern] using ht⟩
    · rintro ⟨⟨e, he, rfl⟩, ht⟩
      exact ⟨e, ⟨he, by simpa only [SosPlanarHistoryCode.normalize_pattern] using ht⟩, rfl⟩

local instance sosHistoryProjectiveCodeInstance1 (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance sosHistoryProjectiveCodeInstance2 {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- On a common chart the actual periodic gas, observed in two nested
windows, reads the larger coded list by restriction to the smaller
window. This applies whenever the larger observed family fits in the
chart, even if other components of the atom do not fit. -/
theorem sosPhysicalChartHistoryObservation_subwindow
    {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalRadiusHistoryChart φ β ρ center)
    (X : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
      (sosAllowedComponentTypes B φ hφ (C.tiles.image (projectPeriodicTile n a b))))
    {A W : Finset HexVertex} (hAW : A ⊆ W)
    (hW : ∀ w ∈ W, periodDistance true (triangleCenter w) center ≤ ρ+1) :
    let read (S : Finset HexVertex) :=
      sosPhysicalChartHistoryObservation B φ hφ C.tiles C.inReference center (ρ+1)
        C.tileMargin C.bounded C.geometry C.box C.large
        (localTypeList (sosObservedComponentTypes B φ hφ
          (S.image (quotientHex (diagonalLattice n a b)))) X.val.val)
    sosRestrictPlanarHistoryObservation A (read W) = read A := by
  dsimp only
  have hA : ∀ w ∈ A, periodDistance true (triangleCenter w) center ≤ ρ+1 :=
    fun w hw => hW w (hAW hw)
  rw [sosPhysicalChartHistoryObservation_local B φ hφ C.tiles C.inReference center (ρ+1)
    C.tileMargin C.bounded C.geometry C.box C.large X W hW,
    sosPhysicalChartHistoryObservation_local B φ hφ C.tiles C.inReference center (ρ+1)
    C.tileMargin C.bounded C.geometry C.box C.large X A hA]
  exact congrArg SosPlanarHistoryObservation.ofCodes
    (sosPlanarWindowHistoryCodes_subwindow β C.tiles _ _ hAW)

end
end TiltedIsing.Impl.Transfer
end
