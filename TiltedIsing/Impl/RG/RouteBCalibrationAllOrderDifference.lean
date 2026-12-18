-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale
public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget
import TiltedIsing.Impl.RG.RouteBMatchedBudget

/-! # Full endpoint difference at the common calibration prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 TiltedIsing.Impl.Reference.Packet7R1

/-- The all-order runs share the ordinary histories, singleton contacts and
relative covariance of the two-source runs at the same source scale. Their
full endpoint prices supply the new seed difference, with one enlarged
constant for the endpoint and all shell increments. -/
theorem packet9RouteB_allOrderDifferenceAt_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {ell : ℂ} {κ b ρ c₁ cΓ K E Cz Cs δ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ)
    (hX : (X.routeBAllOrderScale ell).Admissible κ b ρ E Cz Cs c₁ cΓ 1 δ 0 0)
    (hY : (Y.routeBAllOrderScale ell).Admissible κ b ρ E Cz Cs c₁ cΓ 1 δ 0 0)
    (hXY : Packet8RouteBDifferenceAt (X.routeBScale ell) (Y.routeBScale ell) c₁ cΓ ρ κ b K) :
    ∃ Q, Packet8RouteBDifferenceAt
      (X.routeBAllOrderScale ell) (Y.routeBAllOrderScale ell) c₁ cΓ ρ κ b Q := by
  obtain ⟨hK, hBudget⟩ := hXY
  have hShell j := (hBudget j).2.2.2 j le_rfl
  exact packet8RouteB_differenceBudget_of_matchedBounds _ _ hb hδ hE h₁ hΓ hK hK hK hX hY
    (fun j => (hShell j).2.1)
    (fun j e v w => by
      change ‖(X.routeBScale ell).source j e v w - (Y.routeBScale ell).source j e v w‖ ≤ _
      simpa only [zero_mul, Real.rpow_zero, mul_one] using (hShell j).2.2.1 e v w)
    (fun j => (hShell j).2.2.2)

end TiltedIsing.Impl.RG.Weak51
end
