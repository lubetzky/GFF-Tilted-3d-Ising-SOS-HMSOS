-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedLocal
public import TiltedIsing.Impl.RG.RouteBReferenceQuarticContactRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
import TiltedIsing.Impl.Reference.PlanePrescribedDilation

/-! # Conserved local reads of the grouped ordinary quartic cuts -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem quarticRead_of_degree_eq {f : ℕ} (h : f = 4)
    (D : AdaptedInfraredCutoffData) (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane)
    (β : ReceiverLegs f) (A : VM f 0)
    (trim : NativePositionTrim f 0 (selectedPlaneDirections ∘ β)) :
    receiverAlt (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ)
      (fun γ p => if γ = β then receiverLocal D (selectedPlaneDirections ∘ β) A p else 0) =
      nativePositionQuarticContactSign α nativePositionLocalQuarticColors *
        nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP (Prod.fst ∘ β) 1 A
          (.inr nativePositionLocalQuarticColors) := by
  subst f
  exact packet9RouteB_receiverAlt_quarticLocal_eq_contact D α β A μ trim

/-- The exterior local read on a grouped cut of degree four is its raw
canonical quartic contact with the orientation of the tested word. -/
theorem packet9RouteB_ordinaryCutLocal_eq_quarticContact
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (q : Σ r, FiniteWindowGroupedCutIndex r)
    (h : (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane) :
    packet9RouteB_ordinaryCutLocal D g j U q
      (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ) =
      nativePositionQuarticContactSign α nativePositionLocalQuarticColors *
        finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U
          (.inr nativePositionLocalQuarticColors) q := by
  let K := finiteWindowGroupedCut q.2.1 q.2.2
  let dirs (i : Fin (q.1+1)) := selectedPlaneDirections ∘ (q.2.1 i).2
  let β : ReceiverLegs K.degree := fun l =>
    let a := K.pick (.inr (.inr l))
    (q.2.1 a.1).2 a.2
  let G := nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)
  let A := finiteWindowGroupedOrdinaryCutAt G U q.2
  have hG : G = nativePositionShellGeometryP D g j := rfl
  have hSrc : (Fin.elim0 : Fin 0 → Σ _ : Fin (q.1+1), Fin 0) = noSource q.1 :=
    Subsingleton.elim _ _
  have hA : A = K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource q.1)
      (fun i => U (q.2.1 i).1.val 0 (q.2.1 i).2 Fin.elim0) (fun _ => 1)
      ((q.1+1 : ℕ) : ℂ)⁻¹ := by
    unfold A finiteWindowGroupedOrdinaryCutAt
    rw [hG, hSrc, Nat.cast_add, Nat.cast_one]
  have hRead := quarticRead_of_degree_eq h D α μ β A (K.trim dirs (nativePositionSourceDegree_le 0))
  unfold packet9RouteB_ordinaryCutLocal finiteWindowGroupedPlaneOrdinaryContact
  dsimp only
  rw [← hA]
  exact hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
