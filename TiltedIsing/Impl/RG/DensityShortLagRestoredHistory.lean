-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The restored ordinary kernel leaves the signed reference pairing and
the outgoing divisor at the native shell's values. -/
theorem shortLag_restoredReference_receivingHistory
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    (∀ j, 1 + routeBReferenceIncoming D g j ≠ 0) →
    (X.history 0).2 = 0 ∧
    ∀ j, X.paired j = sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j) ∧
      (X.history (j+1)).2 = X.outgoing j ∧ 1 + X.outgoing j = nativeDivisor D g (j+1) := by
  intro D X hRatio
  refine ⟨rfl, fun j => ⟨?_, rfl, rfl⟩⟩
  exact (routeBOrientedTaylorRun_paired_eq_nativeShell A b g c V hfin j (hRatio j)).1

/-- On a fixed native chart the two lattice flavors select distinct
oriented chiralities. -/
theorem shortLag_nativeChirality_ne_of_flavor_ne
    (D : AdaptedInfraredCutoffData) {u v : Fin 2} (h : u ≠ v) :
    packet7C3Chirality (referenceLatticeOrientedFlavor D u) ≠
      packet7C3Chirality (referenceLatticeOrientedFlavor D v) := by
  have hDistinct : referenceLatticeOrientedFlavor D u ≠ referenceLatticeOrientedFlavor D v := by
    intro hEq
    apply h
    simpa only [referenceLatticeOrientedFlavor_involutive] using
      congrArg (referenceLatticeOrientedFlavor D) hEq
  generalize referenceLatticeOrientedFlavor D u = u' at *
  generalize referenceLatticeOrientedFlavor D v = v' at *
  fin_cases u' <;> fin_cases v' <;> first | exact fun _ => hDistinct rfl | decide

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
