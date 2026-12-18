-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ThirdStageFootprint
public import TiltedIsing.Impl.Tetris.QuotientActualBudget

/-! # The actual first-fiber footprint budget carrier

Eq. (3.24) [`eq:interface-first-budget`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`]. The footprint restriction here uses physical
plaquette orbits, not just transverse support cardinality. Activities are the
actual excess-weighted quotient fibers. No numerical budget bound is asserted.

## Dependencies and constants

There is no declaration for `eq:interface-first-budget` or for its uniform
bridge. The planar `positiveBudget` in `Tetris/ActivitiesPositiveBudget.lean`
already places both constants before its height `h`. Its proof uses:

* `activitiesBinomialTail`, threshold 320, independent of the reference;
* `positiveBudget_gasBound`, the same threshold, with the absolute factor 36
 from eighteen incident neighborhoods and the activity factor two;
* `supportCount`, constants 256 and 128, before every reference and patch;
* `budgetSupportWeight_bound`, retaining C and replacing the threshold by
 `max β₀ 128`;
* `positiveBudget`, choosing `36 + C` and `max (max β₁ β₂) 0`.

Thus the planar chain has no dependence on `S` hidden in a constant or threshold.
It cannot supply the source torus budget: actual quotient activities, including
whole-torus supports, are different fibers. The current
`quotientActualBudgetSum_le_exp_of_activityBound` requires an activity-bound
premise. `quotientSupportWeightSum_le_count` and the lower excess bound do not
bound the multiplicities in that activity. The missing unconditional quotient
activity estimate is still needed, followed by the quotient analogue of
the compatible-arrow sum and the footprint restriction below. In particular,
this module does not label the planar result as a uniform torus first-fiber result.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Oriented physical plaquette orbits, retaining direction and occupied-side labels
(Definition 3.14 [`def:history-footprint`]; eq. (3.24) [`eq:interface-first-budget`]). The cube quotient is the physical carrier. -/
abbrev QuotientOrientedFace (Q : FiniteTransverseQuotient) :=
  (PhysicalQuotientCarrier Q × Fin 3) × Bool

/-- Project an oriented common-lift face to its physical plaquette orbit. -/
def quotientOrientedFace (Q : FiniteTransverseQuotient)
    (q : OrientedReferenceFace) : QuotientOrientedFace Q :=
  ((QuotientAddGroup.mk q.1.1, q.1.2), q.2)

/-- Actual reference face orbits of an SOS graph on the finite transverse quotient. -/
def quotientOrientedReferenceFaces (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) : Set (QuotientOrientedFace Q) :=
  quotientOrientedFace Q '' orientedReferenceFaces (sosSpin S.1)

/-- Each member of a finite reference patch is one oriented physical plaquette orbit. -/
abbrev QuotientReferenceFace (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q) :=
  ↥(quotientOrientedReferenceFaces Q S)

/-- The orbit version of `Q_S(D)`, including complete walls, rather than only dots
or the transverse support (§3.3.2 [`sec:interface-first-fiber`]). -/
def thirdStageQuotientFootprint (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) :
    Set (QuotientOrientedFace Q) :=
  quotientOrientedFace Q '' thirdStageFootprint Q (sosSpin S.1) D

/-- Every selected footprint orbit is a face orbit of the same reference. -/
theorem thirdStageQuotientFootprint_subset (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) :
    thirdStageQuotientFootprint Q S D ⊆ quotientOrientedReferenceFaces Q S :=
  Set.image_mono (thirdStageFootprint_subset Q (sosSpin S.1) D)

/-- Nonempty connected quotient supports with their full reference footprints in `W`.
All quotient supports are considered, including wrapped and whole-torus supports. -/
def interfaceFirstBudgetSupports (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) :
    Finset (Finset (TransverseQuotientSites Q)) := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact (quotientBudgetSupports Q Finset.univ).filter fun D =>
    thirdStageQuotientFootprint Q S (D : Set _) ⊆ (fun q : QuotientReferenceFace Q S => q.val) ''
      (W : Set (QuotientReferenceFace Q S))

/-- Compatible unordered families of footprint-restricted supports (eq. (3.24) [`eq:interface-first-budget`]). -/
def interfaceFirstBudgetFamilies (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) :
    Finset (Finset (Finset (TransverseQuotientSites Q))) :=
  (interfaceFirstBudgetSupports Q S W).powerset.filter QuotientActualSupportsCompatible

/-- The left-hand side of `eq:interface-first-budget` on actual physical face orbits
and actual activities (eq. (3.24) [`eq:interface-first-budget`]). Its upper bound is a separate unproved node. -/
def interfaceFirstBudgetSum (t : ℝ) (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) : ENNReal :=
  ∑ F ∈ interfaceFirstBudgetFamilies Q S W,
    ∏ D ∈ F, quotientDefectActivity t Q S (D : Set _)

/-- The empty family is present for every reference patch, including the empty patch. -/
theorem interfaceFirstBudgetSum_one_le (t : ℝ) (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) :
    1 ≤ interfaceFirstBudgetSum t Q S W := by
  have hempty : ∅ ∈ interfaceFirstBudgetFamilies Q S W := by
    simp [interfaceFirstBudgetFamilies, QuotientActualSupportsCompatible]
  have h := Finset.single_le_sum
    (fun (F : Finset (Finset (TransverseQuotientSites Q))) _ =>
      (show (0 : ENNReal) ≤ ∏ D ∈ F, quotientDefectActivity t Q S (D : Set _) from bot_le)) hempty
  simpa [interfaceFirstBudgetSum] using h

end
end TiltedIsing.Impl.Interface
