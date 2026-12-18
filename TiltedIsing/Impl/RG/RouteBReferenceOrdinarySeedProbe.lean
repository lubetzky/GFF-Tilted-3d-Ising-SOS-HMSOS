-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedRun
public import TiltedIsing.Impl.Reference.C3QuarticRestartVolume
import TiltedIsing.Impl.Reference.C3QuarticSampledSeedSymbol
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import all TiltedIsing.Impl.Reference.C3QuarticInverse

/-! # The quartic probe of the first prepared ordinary input -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Filter Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

private theorem routeBOrientedTaylorRun_ordinary_isIrrelevant
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) :
    (routeBOrientedTaylorRun A b g c V hfin).ordinary.IsIrrelevant := by
  let G := physicalNativeShellChart A
  let ν (f : ℕ) (α : Fin f → Bool × Bool) :=
    if hf : 2 ≤ f then
      (packet7C3SeedPhysicalFactor G f : ℂ) •
        routeBReferenceUVMeasure G g V f 0 hf Fin.elim0 α (hfin f 0 hf Fin.elim0 α)
    else 0
  let ζ := 1 + nativeStepRatio G g 0
  let K := (o4PretrimEndpoint G (packet7C3OrdinaryPhysicalCoefficients G ν)).normalize ζ
  change (packet7C3SampledOrdinarySeed G ν ζ).IsIrrelevant
  have hTrim := packet7C3SampledOrdinarySeed_eq_trim_pretrimEndpoint G ν ζ
  change packet7C3SampledOrdinarySeed G ν ζ = @JetKernel.trim (jetF54SamplingKernel G) _ K G.shell 0 at hTrim
  rw [hTrim]
  letI : JetSamplingKernel := jetF54SamplingKernel G
  exact K.trim_isIrrelevant G.shell 0

/-- The oriented run starts with the trimmed ordinary seed. With the
stored zero ratio at shell zero its actual ordinary input has zero
local quartic. -/
theorem routeBOrientedTaylorRun_firstOrdinary_quartic_eq_zero_of_finiteAt
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let D := physicalKernelChart A false
    let X := (routeBOrientedTaylorRun A b g c V hfin).toPrimitive
    let G := physicalNativeShellChart A
    X.ordinary.FiniteAt κ ρ s →
    ((D.input (X.state 0).1 (X.ordinaryPrefix 0)).localReadout (infraredScale G.shell 0)).quartic = 0 := by
  intro D X G hm
  rw [D.first_input_eq_endpoint _ rfl]
  exact congrArg JetLocalCoefficients.quartic
    ((routeBOrientedTaylorRun_ordinary_isIrrelevant A b g c V hfin).localReadout_eq_zero
      hm hκ hρ hs (infraredScale G.shell 0))

/-- Restoring the native incoming quartic to the trimmed seed gives the
correct first local quartic in the zero-ratio preparation. The
replacement uses the already normalized native coupling. -/
theorem routeBOrientedTaylorRun_restoredOrdinary_firstQuartic_of_finiteAt
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalKernelChart A false
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let X := routeBOrientedTaylorRun A b g c V hfin
    let localJet := JetKernel.localize D.p s ⟨0, 0, packet7C3Quartic G g 0⟩
    let Y := ({ X with ordinary := localJet.add X.ordinary }).toPrimitive
    X.ordinary.FiniteAt κ ρ s →
    ((D.input (Y.state 0).1 (Y.ordinaryPrefix 0)).localReadout s).quartic =
      packet7C3Quartic G g 0 := by
  intro D G s X localJet Y hm
  rw [D.first_input_eq_endpoint _ rfl]
  exact congrArg JetLocalCoefficients.quartic
    (JetKernel.localReadout_localize_add_irrelevant
      (routeBOrientedTaylorRun_ordinary_isIrrelevant A b g c V hfin) hm hκ hρ
      (div_pos G.shell.dStar.property (by positivity)) _)

/-- The corresponding normalized native shell-zero quartic has unit
derivative on the real coupling slice. -/
theorem routeB_nativeFirstQuartic_realPart_hasDerivAt_zero (G : AdaptedInfraredCutoffData) :
    HasDerivAt (fun g : ℝ => (packet7C3Quartic G g 0).re) 1 0 := by
  obtain ⟨_, _, _, h⟩ := packet7C3ComplexQuartic_zeroStop_analytic G
  have h' : HasDerivAt (packet7C3ComplexQuartic G 0) 1 ((0 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero] using h
  simpa only [packet7C3ComplexQuartic_real, Complex.one_re] using quarticRealSlice_hasDeriv h'

/-- The finite sampled ordinary inputs cannot agree with the native
quartic on a neighborhood of the free coupling. -/
theorem routeBOrientedTaylorRun_firstOrdinary_quartic_ne_native_germ
    (A : AdaptedInfraredCutoffData) (b : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) :
    let D := physicalKernelChart A false
    let G := physicalNativeShellChart A
    ¬ (∀ᶠ g : ℝ in 𝓝 0, ∃ hfin κ ρ s, 0 < κ ∧ 0 < ρ ∧ 0 < s ∧
        let X := (routeBOrientedTaylorRun A b g c V hfin).toPrimitive
        X.ordinary.FiniteAt κ ρ s ∧
        ((D.input (X.state 0).1 (X.ordinaryPrefix 0)).localReadout (infraredScale G.shell 0)).quartic =
          packet7C3Quartic G g 0) := by
  intro D G h
  have hEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0]
      (fun g : ℝ => (packet7C3Quartic G g 0).re) := by
    filter_upwards [h] with g hg
    obtain ⟨hfin, κ, ρ, s, hκ, hρ, hs, hm, heq⟩ := hg
    have hZero := routeBOrientedTaylorRun_firstOrdinary_quartic_eq_zero_of_finiteAt
      A b g c V hfin hκ hρ hs hm
    exact (congrArg Complex.re (heq.symm.trans hZero)).symm
  have hDeriv := (routeB_nativeFirstQuartic_realPart_hasDerivAt_zero G).congr_of_eventuallyEq hEq
  exact one_ne_zero (hDeriv.unique (hasDerivAt_const 0 (0 : ℝ)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
