-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstNativeCaps
public import TiltedIsing.Impl.RG.RouteBPhysicalSpatialPrice
import all TiltedIsing.Impl.RG.RouteBPhysicalSpatialPrice
import TiltedIsing.Impl.RG.DensitySelectedOrdinaryAction

/-! # The singleton base at the selected running-disc prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped NNReal

/-- On a matched trajectory, the selected running-word disc supplies
the actual prepared seed. The covariance and ordinary norm can use
the smaller spatial rate required by the translated remainder. -/
theorem packet8RouteBProjected_firstSingletonTest_of_selectedDisc
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp : ℝ}
    (hPlanar : 0 < cPlanar) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSmall : C.c₁ / cPlanar * (M * d) ≤ 1 / 2)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    (t : Fin 3) (r R : ℝ) (A : Pt → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (n : ℕ) :
    let Y := packet8NativeRunYPhysical T
    RouteBTestedEq R (jetAdaptedLowRegion T.native 1) n
      (routeBSmear₁ A t (Y.toPrimitive.sourcePrepared 1))
      (routeBSmear₁ A t (Y.withoutLocalMass.toPrimitive.sourcePrepared 1)) := by
  obtain ⟨cap, hcap, hTest⟩ := packet8RouteBProjected_firstSingletonTest_of_nativeCaps
  let κ := min C.κ cap
  have hκ : 0 < κ := lt_min C.κ_pos hcap
  have hκC : κ ≤ C.κ := min_le_left _ _
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_, _, hRatio, _, hShell, _, hOrd⟩ := hFlow
  let s := infraredScale T.native.shell 0
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hKcap : T.compensated.normAt κ C.ρ s ≤ ENNReal.ofReal (M * d) := by
    have hInit : PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated 0 =
        T.compensated := physicalT2_firstInput _ _ _
    have h := (hOrd 0).1
    rw [hInit] at h
    exact (T.compensated.normAt_le_of_spatialWeight_le (ρ := C.ρ) hs.le hκC).trans h
  have hKsmall : C.c₁ / cPlanar * (T.compensated.normAt κ C.ρ s).toReal ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKcap
    rw [ENNReal.toReal_ofReal hMd] at h
    exact (mul_le_mul_of_nonneg_left h (div_nonneg C.c₁_pos.le hPlanar.le)).trans hSmall
  have hLower := T.prescription_normalization_ge (fun k => (hRatio k).trans (by norm_num)) 0
  have hInv : ‖(T.prescription.normalization 0)⁻¹‖ ≤ 17 / 16 := by
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hLower)]
    linarith only [hLower]
  obtain ⟨R₀, B₀, radii, hRunning, _⟩ := hDisc
  have hRunning' := runningDisc_with_smaller_spatialWeight hκC hρ hRunning
  have hAnalytic := T.runningSourceInput_analyticAt_of_series 0 radii (hRunning'.2.2.2.2 0).1
  let X := (packet8NativeRunYPhysical T).toPrimitive
  let e : Fin 1 → CoefficientRgEdge := fun _ => (0,t)
  have hWord : List.ofFn e = [(0,t)] := by simp [e, List.ofFn_succ]
  have hExterior := (p8YIncoming_exteriorFields_of_isMatched_and_analytic T hT 0 hAnalytic (List.ofFn e)).1
  have hSeed := p8YDiscMass_of_runningWordMass T 0 hκ.le hρ (by norm_num : 0 < (1 : ℕ))
    e (X.sourcePrepared 0 (List.ofFn e)) hExterior
    (fun n hn α x => packet8NativeRunYPhysical_initial_readout_eq_native_of_P188 T hT hCorr hσ
      (by norm_num : 0 < (1 : ℕ)) e (by omega : 0 < n) α x)
    (((hRunning'.2.2.2.2 0).2 (by norm_num : (1 : ℕ) ≠ 0) e).1)
  have hSeed' : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ C.ρ s 0 z * ‖T.correctedSource [(0,t)] z.1 z.2.1 z.2.2‖) := by
    simpa only [hWord, X, packet8NativeRunYPhysical_prepared_zero T hT] using hSeed
  obtain ⟨⟨hSupport, ⟨G⟩⟩, hSmooth⟩ := hShell 0
  have hShell' : SourceRGShellBounds T.native 0 κ C.c₁ cPlanar (T.shells 0) :=
    ⟨⟨hSupport, coefficientRgReferenceTreeControl_of_smallerWeight G hκ.le hκC⟩, hSmooth⟩
  exact hTest T hT hκ (min_le_right _ _) hρ hDegree hShell' hInv
    (hKcap.trans_lt ENNReal.ofReal_lt_top) hKsmall t hSeed' r R A hA hr n

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
