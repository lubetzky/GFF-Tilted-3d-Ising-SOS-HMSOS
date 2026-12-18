-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedReceiving
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory

/-! # Native normalized shell in the two source orientations -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Both orientations have the same full C.3 jet pairing. At depth zero,
the multiplier uses the native UV ratio even though the ratio used to
prepare the already normalized endpoint is zero. -/
theorem routeBOrientedTaylorRun_paired_eq_nativeShell
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) :
    let D := physicalNativeShellChart A
    let P := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    1 + routeBReferenceIncoming D g j ≠ 0 →
    (routeBOrientedTaylorRun A b g c V hfin).toPrimitive.paired j = P ∧
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c V hfin).toPrimitive.paired j = P := by
  intro D P hz
  let h := routeBReferenceCovarianceHistory D g j
  have hRatio (k : ℕ) (hk : k ≤ j) :
      physicalShellRatio h k = nativeStepRatio D g k := by
    simp only [physicalShellRatio, h, routeBReferenceCovarianceHistory, dite_eq_left hk]
  have hZ := criticalComplexCumulativeNormalization_congr_prefix (j-1)
    (fun k hk => hRatio k (hk.trans (Nat.sub_le j 1)))
  have hPair : (physicalKernelChart A true).pair h = P := by
    change sourceRGShellPairing D (criticalComplexShells D (physicalShellRatio h) true j) = P
    apply congrArg (sourceRGShellPairing D)
    funext w q
    simp only [criticalComplexShells, hRatio j le_rfl, hZ]
  have hRun := (packet8RouteBReferenceRun_paired A g c V hfin j hz).trans hPair
  exact ⟨hRun, hRun⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
