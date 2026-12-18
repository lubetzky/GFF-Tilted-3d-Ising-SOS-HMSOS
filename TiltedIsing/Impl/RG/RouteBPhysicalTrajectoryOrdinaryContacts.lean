-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryX
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # Outgoing-divisor scaling and quartic vanishing of the restored ordinary contacts -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The restored contact carries the outgoing divisor to the power of half the label degree. -/
theorem ordContact_scale (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (lab : NativePositionLocalLabel 0) (p : Σ r, FiniteWindowGroupedCutIndex r) :
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j U lab p =
      ζ⁻¹ ^ (nativePositionLocalWordLabels.degree 0 lab / 2) *
        finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab p := by
  unfold finiteWindowGroupedPlaneOrdinaryContact
  exact nativePositionContactAmplitude_eq_rescale _ _ _ _ _ _

/-- Quartic contacts vanish off the canonical colour word. -/
theorem ordContact_quartic_ne (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (β : Fin 4 → Bool × Bool) (hβ : β ≠ nativePositionLocalQuarticColors)
    (p : Σ r, FiniteWindowGroupedCutIndex r) :
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j U (.inr β) p = 0 := by
  unfold finiteWindowGroupedPlaneOrdinaryContact
  exact rawQuarticContact_eq_zero_of_ne _ _ _ _ _ β hβ

/-- Quartic contacts vanish on cuts of degree other than four. -/
theorem ordContact_quartic_off_degree (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (β : Fin 4 → Bool × Bool) (p : Σ r, FiniteWindowGroupedCutIndex r)
    (h : (finiteWindowGroupedCut p.2.1 p.2.2).degree ≠ 4) :
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j U (.inr β) p = 0 := by
  unfold finiteWindowGroupedPlaneOrdinaryContact nativePositionContactAmplitude
  exact dite_eq_right h

/-- Quadratic contacts vanish on cuts of degree other than two. -/
theorem ordContact_quadratic_off_degree (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (l : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2))
    (p : Σ r, FiniteWindowGroupedCutIndex r)
    (h : (finiteWindowGroupedCut p.2.1 p.2.2).degree ≠ 2) :
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j U (.inl l) p = 0 := by
  unfold finiteWindowGroupedPlaneOrdinaryContact nativePositionContactAmplitude
  exact dite_eq_right h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
