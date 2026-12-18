-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2FirstAction
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance s8InitialBoundsFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Retain the marked norm bound using the actual S-8 point's certificate,
packing and tuned parameter. -/
theorem S8SelectedReceiverGuards.point_markedBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {pressure : {x : ℝ // 0 < x}} (h : S8SelectedReceiverGuards S pressure) :
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
    firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β) :=
  h.markedBudget.mono fun _ hBudget _ p => hBudget p.hβ p.ξ p.i p.y p.sites

/-- A wider compensated kernel budget ensures the cutoff-zero receiver
has a finite prepared input. The initial preparation preserves the kernel. -/
theorem S8SelectorPoint.finite_of_compensatedBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {Nseed : ℕ} {β : ℝ} (p : S8SelectorPoint S Nseed β) (hw : p.Marked)
    {κ ρ B : ℝ} (hκ : S.κ.val ≤ κ) (hρ : S.ρ ≤ ρ) :
    let A := movingNativeChart (S.P.O p.i p.y)
    let s := infraredScale (physicalNativeShellChart A).shell 0
    (p.kernel hw).normAt κ ρ s ≤ ENNReal.ofReal B → p.Finite hw := by
  intro A s hBudget
  have hs : 0 < s := div_pos (physicalNativeShellChart A).shell.dStar.property (by positivity)
  have hρ₀ : 0 ≤ S.ρ := (by norm_num : (0 : ℝ) ≤ 2).trans S.rho
  change (PhysicalT2BulkHistory.input A (p.kernel hw) 0).FiniteAt S.κ S.ρ s
  have hInitial : PhysicalT2BulkHistory.input A (p.kernel hw) 0 = p.kernel hw :=
    physicalT2_firstInput A (p.kernel hw) _
  rw [hInitial]
  exact (((p.kernel hw).normAt_le_of_spatialWeight_le hs.le hκ).trans
    (((p.kernel hw).normAt_le_of_degreeWeight_le hs.le hρ₀ hρ).trans hBudget)).trans_lt
    ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG.Packet3
