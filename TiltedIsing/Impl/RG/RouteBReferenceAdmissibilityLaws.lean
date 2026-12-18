-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import all TiltedIsing.Impl.RG.RouteBReferencePhaseZeroRun
import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge
import Mathlib.Tactic

/-! # Initial admissibility laws of the restored reference expansion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The restored reference run starts at zero incoming ratio. The same
compact-family charge support used for its diagonal transports the
phase-zero endpoint under the exact Item 5 translation test. -/
theorem routeBRestoredInitialOrdinaryQuartic_initialLaws_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0) :
    let D := physicalKernelChart A false
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    (X.history 0).2 = 0 ∧ SourceLaw X.initial ∧ SourceTranslation D.p X.initial := by
  intro D X
  refine ⟨rfl, packet8RouteBReferencePhaseZeroTaylorRun_initial_law A b g (-c) V hfin, ?_⟩
  intro m e f t h n a x
  by_cases hNeutral : (∑ i, referenceFlavorCharge (a i).1) = 0
  · rw [jetWordMomentum_eq_zero_of_referenceFlavorNeutral D.p a hNeutral]
    have hChar : renormalizedLatticeCharacter 0 t = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    rw [hChar, mul_one]
    let G := physicalNativeShellChart A
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    have hTranslated := routeBReferencePhaseZeroSource_translate G b g (-c) W m e f t h n a x
    change (packet8RouteBReferencePhaseZeroTaylorRun A b g (-c) V hfin).initial _ _ _ _ =
      (packet8RouteBReferencePhaseZeroTaylorRun A b g (-c) V hfin).initial _ _ _ _
    simp only [packet8RouteBReferencePhaseZeroTaylorRun, routeBTaylorSeed,
      packet8RouteBReferencePhaseZeroRun, List.length_cons, List.length_ofFn, sourceRGRawNormalize]
    rw [hTranslated]
  · have hZero (p : PosWord) (y : Fin n → Pt) : X.initial p n a y = 0 := by
      have hPrepared := routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport
        A b g c V hfin hV hRatio 0 (p.1 :: p.2) n a y hNeutral
      change X.toPrimitive.sourcePrepared 0 (p.1 :: p.2) n a y = 0 at hPrepared
      rw [X.toPrimitive.sourcePrepared_zero_eq_endpoint rfl] at hPrepared
      exact hPrepared
    rw [hZero, hZero, zero_mul]

end TiltedIsing.Impl.RG.Packet3
