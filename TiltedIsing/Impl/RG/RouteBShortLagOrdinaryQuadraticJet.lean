-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1Interface
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import TiltedIsing.Impl.RG.JetKernelMoments
import TiltedIsing.Impl.Reference.JointStepGuards

/-! # The vanishing ordinary quadratic jet of the sampled bulk -/

public section

open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The sampled bulk history has zero mass and first derivative in the
quadratic sector along every momentum ray. Its quartic contact contributes
only in degree four. -/
theorem routeB_bulk_quadraticJet_zero_of_finiteAt
    (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hFin : (bulk D ν g j).FiniteAt κ ρ (infraredScale D.shell j))
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) :
    (bulk D ν g j).symbol 1 α 0 = 0 ∧
      HasDerivAt (fun t : ℝ => (bulk D ν g j).symbol 1 α (fun l => t • q l)) 0 0 := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D
    (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true)
  let H := packet7C3NativeOrdinaryHistory D g
  let V := packet7C3SampledOrdinarySeed D (ν g) (1 + packet7C3SelectedNativeRatios D g 0)
  let I := G.irrelevantFlow D.shell H V j
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hI : I.IsIrrelevant := G.irrelevantFlow_isIrrelevant D.shell H V j
  have hValue (a : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) :
      (bulk D ν g j).value 2 a x = I.value 2 a x := by
    change (G.flowInput D.shell H V j).value 2 a x = _
    rw [JetKernelIntegration.flowInput]
    change (JetKernel.localize D.shell.p s (H.localCoefficients j)).value 2 a x + I.value 2 a x = _
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite, H, packet7C3NativeOrdinaryHistory]
  have hSymbol (u : Fin 2 → ℝ × ℝ) :
      (bulk D ν g j).symbol 1 α u = I.symbol 1 α u := by
    simp only [JetKernel.symbol, hValue]
  refine ⟨(hSymbol 0).trans (hI.quadratic_symbol_zero α), ?_⟩
  simp only [hSymbol]
  exact hI.quadratic_symbolLine_hasDerivAt_zero α q
    (fun m => by simpa only [hValue] using
      (hFin.pinned_summable hκ.le hρ hs 0 (fun i => (α i, m i))))
    (fun m => by simpa only [hValue] using
      (hFin.fourier_moment_summable hκ hρ hs 0 (fun i => (α i, m i)) q))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
