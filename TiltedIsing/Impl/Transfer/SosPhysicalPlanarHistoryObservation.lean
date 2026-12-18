-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryKernel
public import TiltedIsing.Impl.Sos.ConditionalLocalityNode
public import TiltedIsing.Impl.Transfer.SosPhysicalRestrictedRadius

/-! # Coding the actual finite-volume SOS history list

The complete local list in the physical fiber is read in one embedded
chart. The single failure value records escape of a whole component.
Empty lists are successful observations.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section

local instance chartTileDecidableEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- One discrete observation alphabet for all periodic fibers and all
retained finite planar lists. -/
def SosPlanarHistoryObservation := Option (Finset SosPlanarHistoryCode)

instance : TopologicalSpace SosPlanarHistoryObservation := ⊥
instance : DiscreteTopology SosPlanarHistoryObservation := ⟨rfl⟩
instance : MeasurableSpace SosPlanarHistoryObservation := ⊤
instance : DiscreteMeasurableSpace SosPlanarHistoryObservation := ⟨fun _ => trivial⟩
instance : Nonempty SosPlanarHistoryObservation := ⟨(none : Option (Finset SosPlanarHistoryCode))⟩

instance : Countable SosPlanarHistoryObservation := by
  change Countable (Option (Finset SosPlanarHistoryCode))
  infer_instance

/-- The observation of a successfully lifted finite list. -/
def SosPlanarHistoryObservation.ofCodes (L : Finset SosPlanarHistoryCode) :
    SosPlanarHistoryObservation := some L

section Chart
variable {n a b : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r)
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val |
      SosFinitePlanarHistory.faceTile q ∈ Ω},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hnLarge : 6 * (r + historyRadius β + 10) < (n : ℝ))

/-- Lift the entire retained family to its finite planar histories
before dropping the auxiliary periodic realization. -/
def sosPhysicalChartHistoryCodes
    (X : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
      (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b)))) :
    Finset SosPlanarHistoryCode :=
  let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb
  let lift := G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hnLarge
  let hex : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling :=
    ⟨planarHistory_reference φ hφ, hΩ⟩
  let x := sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower
    Ω hΩ hex (lift.symm (E.symm X))
  (Finset.univ : Finset ↥x.1.val).image (fun P => sosPlanarHistoryCode P.val (x.2 P).val)

/-- Periodic list decoder on a fixed embedded chart. The input family is
the actual set of complete quotient types selected before the lift. -/
def sosPhysicalChartHistoryObservation
    (F : Finset (sosOverlapGasCarrier B φ hφ).Carrier) : SosPlanarHistoryObservation :=
  if h : ∃ X : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
      (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b))), X.val.val = F then
    some (sosPhysicalChartHistoryCodes B φ hφ Ω hΩ center r hn hb G hbox hnLarge h.choose)
  else none

/-- Every chart-contained family is read in its entirety. -/
theorem sosPhysicalChartHistoryObservation_of_allowed
    (X : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
      (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b)))) :
    sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge X.val.val =
      (some (sosPhysicalChartHistoryCodes B φ hφ Ω hΩ center r hn hb G hbox hnLarge X) :
        Option (Finset SosPlanarHistoryCode)) := by
  have h : ∃ Y : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
      (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b))), Y.val.val = X.val.val :=
    ⟨X, rfl⟩
  have he : h.choose = X := Subtype.ext (Subtype.ext h.choose_spec)
  calc
    _ = some (sosPhysicalChartHistoryCodes B φ hφ Ω hΩ center r hn hb G hbox hnLarge h.choose) :=
      dite_eq_left h
    _ = _ := congrArg (fun Y => some
      (sosPhysicalChartHistoryCodes B φ hφ Ω hΩ center r hn hb G hbox hnLarge Y)) he

/-- Read the observation from the complete physical history, using the
physical component decomposition and the actual local type list. -/
def sosPhysicalCompleteHistoryObservation
    (A : Finset (QuotientHexVertex (diagonalLattice n a b)))
    (h : twoStepHistory n a b φ hφ) : SosPlanarHistoryObservation :=
  sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge
    (localTypeList (sosObservedComponentTypes B φ hφ A)
      (sosHistory_overlapGasEquiv B φ hφ h).val)

theorem sosPhysicalChartHistoryObservation_eq_none_iff
    (F : Family (sosOverlapGasCarrier B φ hφ)) :
    sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge F.val =
      (none : Option (Finset SosPlanarHistoryCode)) ↔
      ∃ d ∈ F.val, ¬ d.1 ⊆ Ω.image (projectPeriodicTile n a b) := by
  let D : Set (sosOverlapGasCarrier B φ hφ).Carrier :=
    sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b))
  change sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge F.val =
    (none : Option (Finset SosPlanarHistoryCode)) ↔ ∃ d ∈ F.val, d ∉ D
  by_cases hgood : (F.val : Set (sosOverlapGasCarrier B φ hφ).Carrier) ⊆ D
  · let X : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) D := ⟨F, hgood⟩
    change sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge X.val.val =
      (none : Option (Finset SosPlanarHistoryCode)) ↔ _
    rw [sosPhysicalChartHistoryObservation_of_allowed]
    constructor
    · intro he
      cases he
    · rintro ⟨d, hd, hbad⟩
      exact (hbad (hgood hd)).elim
  · have hs : ¬ (∃ X : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ) D, X.val.val = F.val) := by
      rintro ⟨X, hX⟩
      apply hgood
      rw [← hX]
      exact X.property
    have hn' : sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge F.val =
        (none : Option (Finset SosPlanarHistoryCode)) := dite_eq_right hs
    rw [hn']
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    by_contra! h
    exact hgood fun d hd => h d hd

/-- On an actual complete history the failure tag is exactly the source
escape event, so the preceding averaged radius bound applies to it. -/
theorem sosPhysicalCompleteHistoryObservation_eq_none_iff
    (o : FlatDiagonalTorus n a b) (ρ : ℝ)
    (hΩradius : Ω.image (projectPeriodicTile n a b) = sosReferenceRadiusTiles φ o ρ)
    (A : Finset (QuotientHexVertex (diagonalLattice n a b)))
    (h : twoStepHistory n a b φ hφ) :
    sosPhysicalCompleteHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge A h =
      (none : Option (Finset SosPlanarHistoryCode)) ↔
      ∃ d ∈ localTypeList (sosObservedComponentTypes B φ hφ A)
        (sosHistory_overlapGasEquiv B φ hφ h).val,
        ¬ periodicPatternSupport n a b d.1 ⊆ sosTriangleBall n a b o ρ := by
  let F := sosHistory_overlapGasEquiv B φ hφ h
  let A' := sosObservedComponentTypes B φ hφ A
  let X : Family (sosOverlapGasCarrier B φ hφ) :=
    ⟨localTypeList A' F.val, fun _ hd _ he hne =>
      F.property (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hne⟩
  change sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge X.val =
    (none : Option (Finset SosPlanarHistoryCode)) ↔ _
  rw [sosPhysicalChartHistoryObservation_eq_none_iff]
  simp only [hΩradius]
  have heq (d : SosOverlapComponent B φ hφ) :
      d.1 ⊆ sosReferenceRadiusTiles φ o ρ ↔
        periodicPatternSupport n a b d.1 ⊆ sosTriangleBall n a b o ρ :=
    Set.ext_iff.mp (sosAllowedComponentTypes_referenceRadiusTiles B φ hφ o ρ) d
  constructor
  · rintro ⟨d, hd, hn⟩
    exact ⟨d, hd, fun hp => hn ((heq d).mpr hp)⟩
  · rintro ⟨d, hd, hn⟩
    exact ⟨d, hd, fun hp => hn ((heq d).mp hp)⟩

end Chart

end
end TiltedIsing.Impl.Transfer
end
