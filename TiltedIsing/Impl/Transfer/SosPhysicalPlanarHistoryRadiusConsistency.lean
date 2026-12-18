-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryProjectiveCode

/-! # Changing the embedded cutoff of an actual SOS observation

When two nested charts retain a periodic list, every whole component
has the same normalized planar code in both charts.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section

local instance sosHistoryRadiusConsistencyInstance1 (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance sosHistoryRadiusConsistencyInstance2 {n a b : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val) :
    DecidableEq (SosOverlapComponent B φ hφ) := Classical.decEq _

namespace SosPhysicalRadiusHistoryChart

variable {n a b : ℕ+} {β : ℝ} {center center₂ : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (B : SosEnlargedCoefficientScales n a b β)

/-- Allowed complete periodic families at the chart cutoff. -/
abbrev AllowedFamily {ρ : ℝ} (C : SosPhysicalRadiusHistoryChart φ β ρ center) :=
  GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
    (sosAllowedComponentTypes B φ hφ (C.tiles.image (projectPeriodicTile n a b)))

/-- The chart reindexes the complete contained quotient family. -/
abbrev chartEquiv {ρ : ℝ} (C : SosPhysicalRadiusHistoryChart φ β ρ center) :=
  sosPhysicalRestrictedHistoryChartEquiv B φ hφ C.tiles C.inReference center (ρ+1)
    C.tileMargin C.bounded

/-- The auxiliary planar reference used to code this finite patch. -/
abbrev canonicalReference {ρ : ℝ} (C : SosPhysicalRadiusHistoryChart φ β ρ center) :=
  sosPlanarWindowReference C.tiles
    ⟨planarHistory_reference φ hφ, C.inReference⟩

/-- Lift and normalize one complete component of the chart family. -/
def componentCode {ρ : ℝ} (C : SosPhysicalRadiusHistoryChart φ β ρ center)
    (d : SosPeriodicLiftedWindowHistory B φ hφ C.tiles) (P : ↥d.1.val) :
    SosPlanarHistoryCode :=
  let p := (C.componentEquiv hφ B P.val (sosPlanarWindowCollection_member C.tiles d.1 P).1).symm (d.2 P)
  (sosPlanarHistoryCode P.val p.val).normalize (planarHistory_reference φ hφ)

/-- The normalized chart code can be computed on the original periodic reference lift. -/
theorem chartHistoryCodes_normalized {ρ : ℝ}
    (C : SosPhysicalRadiusHistoryChart φ β ρ center)
    (d : SosPeriodicLiftedWindowHistory B φ hφ C.tiles) :
    (sosPhysicalChartHistoryCodes B φ hφ C.tiles C.inReference center (ρ+1)
      C.tileMargin C.bounded C.geometry C.box C.large (chartEquiv hφ B C d)).image
        (SosPlanarHistoryCode.normalize (canonicalReference hφ C)) =
      (Finset.univ : Finset ↥d.1.val).image (componentCode hφ B C d) := by
  unfold sosPhysicalChartHistoryCodes
  dsimp only
  have he := (chartEquiv hφ B C).symm_apply_apply d
  change (sosPhysicalRestrictedHistoryChartEquiv B φ hφ C.tiles C.inReference center (ρ+1)
    C.tileMargin C.bounded).symm (chartEquiv hφ B C d) = d at he
  rw [he, Finset.image_image]
  apply Finset.image_congr
  intro P _
  exact sosPlanarHistoryCode_normalize_transport
    (planarHistory_reference φ hφ) (canonicalReference hφ C) β B.radiusLower P.val
    (fun _ ht => C.inReference ((sosPlanarWindowCollection_member C.tiles d.1 P).1 ht))
    (fun _ ht => Classical.choose_spec
      (show ∃ ψ : PlanarFootprintReference, (C.tiles : Set _) ⊆ ψ.tiling from
        ⟨planarHistory_reference φ hφ, C.inReference⟩)
      ((sosPlanarWindowCollection_member C.tiles d.1 P).1 ht))
    (sosPlanarWindowCollection_member C.tiles d.1 P).2
    ((C.componentEquiv hφ B P.val (sosPlanarWindowCollection_member C.tiles d.1 P).1).symm (d.2 P))

private theorem chartComponentCode_eq {ρ₁ ρ₂ : ℝ}
    (C₁ : SosPhysicalRadiusHistoryChart φ β ρ₁ center)
    (C₂ : SosPhysicalRadiusHistoryChart φ β ρ₂ center₂)
    (d₁ : SosPeriodicLiftedWindowHistory B φ hφ C₁.tiles)
    (d₂ : SosPeriodicLiftedWindowHistory B φ hφ C₂.tiles)
    (P : ↥d₁.1.val) (Q : ↥d₂.1.val) (hp : P.val = Q.val)
    (hd : sosChartPeriodicComponent B φ hφ C₁.tiles d₁ P =
      sosChartPeriodicComponent B φ hφ C₂.tiles d₂ Q) :
    componentCode hφ B C₁ d₁ P = componentCode hφ B C₂ d₂ Q := by
  rcases P with ⟨P, hP⟩
  rcases Q with ⟨Q, hQ⟩
  change P = Q at hp
  subst Q
  have hh : d₁.2 ⟨P, hP⟩ = d₂.2 ⟨P, hQ⟩ := by
    have he := Sigma.mk.inj_iff.mp hd
    exact eq_of_heq he.2
  unfold componentCode
  simp only [hh]
  rw [sosPhysicalRadiusHistoryChart_lift_eq_of_commonPattern hφ B C₁ C₂ P]

/-- Identical complete quotient families in nested charts induce
identical complete planar observations after component normalization. -/
theorem normalizedHistoryObservation_eq_of_nested
    {ρ₁ ρ₂ : ℝ} (C₁ : SosPhysicalRadiusHistoryChart φ β ρ₁ center)
    (C₂ : SosPhysicalRadiusHistoryChart φ β ρ₂ center₂) (htiles : C₁.tiles ⊆ C₂.tiles)
    (X₁ : AllowedFamily hφ B C₁) (X₂ : AllowedFamily hφ B C₂)
    (hX : X₁.val.val = X₂.val.val) :
    let read {ρ : ℝ} {center : DiagonalPoint} (C : SosPhysicalRadiusHistoryChart φ β ρ center)
        (X : AllowedFamily hφ B C) :=
      sosNormalizePlanarHistoryObservation (canonicalReference hφ C)
        (sosPhysicalChartHistoryObservation B φ hφ C.tiles C.inReference center (ρ+1)
          C.tileMargin C.bounded C.geometry C.box C.large X.val.val)
    read C₁ X₁ = read C₂ X₂ := by
  obtain ⟨d₁, rfl⟩ := (chartEquiv hφ B C₁).surjective X₁
  obtain ⟨d₂, rfl⟩ := (chartEquiv hφ B C₂).surjective X₂
  dsimp only
  rw [sosPhysicalChartHistoryObservation_of_allowed, sosPhysicalChartHistoryObservation_of_allowed]
  change SosPlanarHistoryObservation.ofCodes (_ : Finset SosPlanarHistoryCode) =
    SosPlanarHistoryObservation.ofCodes (_ : Finset SosPlanarHistoryCode)
  apply congrArg SosPlanarHistoryObservation.ofCodes
  dsimp only
  rw [chartHistoryCodes_normalized, chartHistoryCodes_normalized]
  have hm₁ := sosPhysicalRestrictedHistoryChartEquiv_family B φ hφ C₁.tiles C₁.inReference
    center (ρ₁+1) C₁.tileMargin C₁.bounded d₁
  have hm₂ := sosPhysicalRestrictedHistoryChartEquiv_family B φ hφ C₂.tiles C₂.inReference
    center₂ (ρ₂+1) C₂.tileMargin C₂.bounded d₂
  have hX := hm₁.symm.trans (hX.trans hm₂)
  have heq {P : ↥d₁.1.val} {Q : ↥d₂.1.val}
      (he : sosChartPeriodicComponent B φ hφ C₁.tiles d₁ P =
        sosChartPeriodicComponent B φ hφ C₂.tiles d₂ Q) : P.val = Q.val := by
    have hP := (sosPlanarWindowCollection_member C₁.tiles d₁.1 P).1.trans
      htiles
    have hQ := (sosPlanarWindowCollection_member C₂.tiles d₂.1 Q).1
    have hs := congrArg Sigma.fst he
    change P.val.image (projectPeriodicTile n a b) = Q.val.image (projectPeriodicTile n a b) at hs
    have hp := sosKernelPatternPreimage_project (n := n) (Θ₁ := a) (Θ₂ := b)
      (planarHistory_reference φ hφ) C₂.tiles C₂.inReference center₂ (ρ₂+1)
      C₂.tileMargin C₂.bounded P.val hP
    have hq := sosKernelPatternPreimage_project (n := n) (Θ₁ := a) (Θ₂ := b)
      (planarHistory_reference φ hφ) C₂.tiles C₂.inReference center₂ (ρ₂+1)
      C₂.tileMargin C₂.bounded Q.val hQ
    rw [hs] at hp
    exact hp.symm.trans hq
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨P, rfl⟩
    have hP : sosChartPeriodicComponent B φ hφ C₁.tiles d₁ P ∈
        (Finset.univ : Finset ↥d₁.1.val).image (sosChartPeriodicComponent B φ hφ C₁.tiles d₁) :=
      Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩
    obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp (hX ▸ hP)
    exact ⟨Q, (chartComponentCode_eq hφ B C₁ C₂ d₁ d₂ P Q (heq hQ.symm) hQ.symm).symm⟩
  · rintro ⟨Q, rfl⟩
    have hQ : sosChartPeriodicComponent B φ hφ C₂.tiles d₂ Q ∈
        (Finset.univ : Finset ↥d₂.1.val).image (sosChartPeriodicComponent B φ hφ C₂.tiles d₂) :=
      Finset.mem_image.mpr ⟨Q, Finset.mem_univ _, rfl⟩
    obtain ⟨P, _, hP⟩ := Finset.mem_image.mp (hX.symm ▸ hQ)
    exact ⟨P, chartComponentCode_eq hφ B C₁ C₂ d₁ d₂ P Q (heq hP) hP⟩

/-- Complete-history observation with the auxiliary chart's component
height removed. -/
def normalizedObservation {ρ : ℝ} (C : SosPhysicalRadiusHistoryChart φ β ρ center)
    (F : Finset (sosOverlapGasCarrier B φ hφ).Carrier) : SosPlanarHistoryObservation :=
  sosNormalizePlanarHistoryObservation (canonicalReference hφ C)
    (sosPhysicalChartHistoryObservation B φ hφ C.tiles C.inReference center (ρ+1)
      C.tileMargin C.bounded C.geometry C.box C.large F)

/-- Increasing the cutoff leaves the actual normalized observation
unchanged on every complete quotient list already contained in the
smaller chart. -/
theorem normalizedObservation_eq_of_contained {ρ₁ ρ₂ : ℝ}
    (C₁ : SosPhysicalRadiusHistoryChart φ β ρ₁ center)
    (C₂ : SosPhysicalRadiusHistoryChart φ β ρ₂ center₂) (htiles : C₁.tiles ⊆ C₂.tiles)
    (F : Family (sosOverlapGasCarrier B φ hφ))
    (hF : ∀ d ∈ F.val, d.1 ⊆ C₁.tiles.image (projectPeriodicTile n a b)) :
    normalizedObservation hφ B C₁ F.val = normalizedObservation hφ B C₂ F.val := by
  let X₁ : AllowedFamily hφ B C₁ := ⟨F, hF⟩
  let X₂ : AllowedFamily hφ B C₂ :=
    ⟨F, fun d hd => (hF d hd).trans (Finset.image_subset_image htiles)⟩
  exact normalizedHistoryObservation_eq_of_nested hφ B C₁ C₂ htiles X₁ X₂ rfl

local instance sosHistoryRadiusConsistencyInstance3 {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The whole quotient components incident to the requested triangles. -/
def observeFamily (F : Family (sosOverlapGasCarrier B φ hφ))
    (A : Finset HexVertex) : Family (sosOverlapGasCarrier B φ hφ) :=
  let A' := A.image (quotientHex (diagonalLattice n a b))
  ⟨localTypeList (sosObservedComponentTypes B φ hφ A') F.val,
    fun _ hd _ he hne => F.property (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hne⟩

private theorem observeFamily_subwindow
    (F : Family (sosOverlapGasCarrier B φ hφ)) {A W : Finset HexVertex} (hAW : A ⊆ W) :
    observeFamily hφ B (observeFamily hφ B F W) A = observeFamily hφ B F A := by
  apply Subtype.ext
  ext d
  simp only [observeFamily, localTypeList, Finset.mem_filter]
  constructor
  · exact fun ⟨⟨hd, _⟩, ha⟩ => ⟨hd, ha⟩
  · rintro ⟨hd, ha⟩
    exact ⟨⟨hd, fun hw => ha (hw.mono_right (Finset.image_subset_image hAW))⟩, ha⟩

/-- The one code of the actual full local component list at a finite
triangle window, before any probability or winding limit is taken. -/
def completeObservation {ρ : ℝ} (C : SosPhysicalRadiusHistoryChart φ β ρ center)
    (A : Finset HexVertex) (q : twoStepHistory n a b φ hφ) :
    SosPlanarHistoryObservation :=
  normalizedObservation hφ B C (observeFamily hφ B (sosHistory_overlapGasEquiv B φ hφ q) A).val

/-- In a larger query contained in the smaller cutoff, restriction of the
complete observation gives the smaller query at any larger embedded
cutoff. The condition concerns only the actual queried components. -/
theorem completeObservation_subwindow_of_contained {ρ₁ ρ₂ : ℝ}
    (C₁ : SosPhysicalRadiusHistoryChart φ β ρ₁ center)
    (C₂ : SosPhysicalRadiusHistoryChart φ β ρ₂ center₂) (htiles : C₁.tiles ⊆ C₂.tiles)
    (q : twoStepHistory n a b φ hφ) {A W : Finset HexVertex} (hAW : A ⊆ W)
    (hW : ∀ w ∈ W, periodDistance true (triangleCenter w) center₂ ≤ ρ₂+1)
    (hF : ∀ d ∈ (observeFamily hφ B (sosHistory_overlapGasEquiv B φ hφ q) W).val,
      d.1 ⊆ C₁.tiles.image (projectPeriodicTile n a b)) :
    sosRestrictPlanarHistoryObservation A (completeObservation hφ B C₁ W q) =
      completeObservation hφ B C₂ A q := by
  let F := sosHistory_overlapGasEquiv B φ hφ q
  let Y := observeFamily hφ B F W
  let X : AllowedFamily hφ B C₂ :=
    ⟨Y, fun d hd => (hF d hd).trans (Finset.image_subset_image htiles)⟩
  have hWW := congrArg Subtype.val (observeFamily_subwindow hφ B F (Finset.Subset.refl W))
  have hAW' := congrArg Subtype.val (observeFamily_subwindow hφ B F hAW)
  have hsub := sosPhysicalChartHistoryObservation_subwindow hφ B C₂ X hAW hW
  change sosRestrictPlanarHistoryObservation A
    (sosPhysicalChartHistoryObservation B φ hφ C₂.tiles C₂.inReference center₂ (ρ₂+1)
      C₂.tileMargin C₂.bounded C₂.geometry C₂.box C₂.large (observeFamily hφ B Y W).val) =
    sosPhysicalChartHistoryObservation B φ hφ C₂.tiles C₂.inReference center₂ (ρ₂+1)
      C₂.tileMargin C₂.bounded C₂.geometry C₂.box C₂.large (observeFamily hφ B Y A).val at hsub
  rw [show (observeFamily hφ B Y W).val = Y.val from hWW,
    show (observeFamily hφ B Y A).val = (observeFamily hφ B F A).val from hAW'] at hsub
  change sosRestrictPlanarHistoryObservation A (normalizedObservation hφ B C₁ Y.val) =
    normalizedObservation hφ B C₂ (observeFamily hφ B F A).val
  rw [normalizedObservation_eq_of_contained hφ B C₁ C₂ htiles Y hF]
  unfold normalizedObservation
  rw [← sosNormalizePlanarHistoryObservation_restrict, hsub]

end SosPhysicalRadiusHistoryChart
end
end TiltedIsing.Impl.Transfer
end
