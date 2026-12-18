-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBJointPreparedAllocation
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalizedIncoming
import TiltedIsing.Impl.RG.RouteBReferenceSelectedJointPreparedAllocation
import TiltedIsing.Impl.RG.RouteBReferenceSelectedOrdinaryContacts

/-! # Selected Route B incoming and allocation from Proposition 10 -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

namespace PlaneContract

/-- The selected localized incoming identity with the ordinary contacts supplied
by the derivative track on the same reference run. -/
theorem packet9RouteB_selectedLocalizedIncoming_of_approvedInputs
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    Packet9RouteBSelectedLocalizedIncoming support :=
  packet9RouteB_selectedLocalizedIncoming_of_proposition10 support hsupport hPrinted
    (packet9RouteB_selectedOrdinaryContacts_of_proposition10 support hsupport hPrinted)

end PlaneContract

/-- The allocation on the selected localized reference state, with the
ordinary contacts supplied by the derivative track. -/
theorem packet9RouteB_selectedJointPreparedAllocation_of_approvedInputs
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ sMax > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b), s.val ≤ sMax →
      ∀ band : ℝ, 0 < band → 2 * band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        ∀ (V : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ),
          V.PinnedViaUV (physicalNativeShellChart A) →
        ∀ (m : ℕ) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (k₀ : ℕ+),
          3 ≤ m + 1 → R / ((k₀ : ℕ) : ℝ) ≤ band →
          ((m + 1 : ℕ) : ℝ) * (R / ((k₀ : ℕ) : ℝ)) < 2 * Real.pi →
          ∃ T : State, Packet9RouteBJointPreparedAllocation A band g c V hfin T m ε R S k₀ :=
  packet9RouteB_selectedJointPreparedAllocation_of_proposition10 support hsupport hPrinted
    (packet9RouteB_selectedOrdinaryContacts_of_proposition10 support hsupport hPrinted)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
