-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryDecomp
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryLocalMatch
public import TiltedIsing.Impl.RG.RouteBKeptTrajectory
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryKeptInputs

/-! # The ordinary table read on its zero-source sector -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The ordinary table on the common contraction carrier reads the zero-source sector. -/
@[expose] noncomputable def ordX (U : SelectedPlaneWords) : SelectedPlaneWords :=
  finiteWindowOrdinaryAsPlaneWords (fun q => U q.1 0 q.2.1 q.2.2)

theorem ordX_cutAt (G : NativePositionShellGeometry) (U : SelectedPlaneWords) {r : ℕ}
    (p : FiniteWindowGroupedCutIndex r) :
    finiteWindowGroupedOrdinaryCutAt G (ordX U) p = finiteWindowGroupedOrdinaryCutAt G U p := rfl

theorem ordX_remainder (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (p : Σ r, FiniteWindowGroupedCutIndex r) (α : Fin (finiteWindowGroupedCut p.2.1 p.2.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut p.2.1 p.2.2).degree 0 → Plane) :
    packet9RouteB_ordinaryCutRemainder D g j (ordX U) p α μ =
      packet9RouteB_ordinaryCutRemainder D g j U p α μ := rfl

theorem ordX_local (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (p : Σ r, FiniteWindowGroupedCutIndex r) (α : Fin (finiteWindowGroupedCut p.2.1 p.2.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut p.2.1 p.2.2).degree 0 → Plane) :
    packet9RouteB_ordinaryCutLocal D g j (ordX U) p α μ =
      packet9RouteB_ordinaryCutLocal D g j U p α μ := rfl

theorem ordX_contact (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (l : NativePositionLocalLabel 0) (p : Σ r, FiniteWindowGroupedCutIndex r) :
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j (ordX U) l p =
      finiteWindowGroupedPlaneOrdinaryContact D z ζ j U l p := rfl

theorem ordX_mass (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    RouteBKeptWeightedOrdinaryCutMass D g j (ordX U) ↔ RouteBKeptWeightedOrdinaryCutMass D g j U :=
  Iff.rfl

theorem ordX_kinetic (D : AdaptedInfraredCutoffData) (g : ℝ) (k : ℕ)
    (l : NativePositionLocalLabel 0) :
    finiteWindowKineticContacts (nativeStepRatio D (g : ℂ) k) 0 l =
      nativePositionKineticContacts D g k 0 l := by
  cases l with
  | inl q => 
    obtain ⟨β, s⟩ := q
    rcases s with _ | ⟨field, axis⟩ <;> rfl
  | inr _ => rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
