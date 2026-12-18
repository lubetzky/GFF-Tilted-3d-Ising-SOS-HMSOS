-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardAbsorbed
public import Mathlib.Analysis.Analytic.Constructions
import all TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

attribute [local instance] finiteHolomorphyFinite finiteHolomorphyRing finiteHolomorphyAlgebra
  finiteHolomorphyAddGroup finiteHolomorphySMul

/-- The finite-period tested terminal is holomorphic wherever the
incoming ordinary and marked reads are holomorphic and the retained
vacuum is nonzero. The final covariance is independent of coupling. -/
theorem packet7C3WardTestedTerminalScalar_analyticAt_of_reads
    (D : AdaptedInfraredCutoffData) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (H : ℕ) {g : ℂ} :
    let c := packet7InitialRadius D
    let V (z : ℂ) := gmt20NativePotential (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian z H L
    let A (z : ℂ) := packet7C3WardAbsorbedMarks D z L ω₁ ω₂ a₁ a₂ H
    let C := packet7C3RetainedCovariance D L H
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun z => read (V z)) g ∧
      AnalyticAt ℂ (fun z => read (A z).1) g ∧
      AnalyticAt ℂ (fun z => read (A z).2.1) g ∧
      AnalyticAt ℂ (fun z => read (A z).2.2) g) →
    scalarPart (packet7C3IntegrateMarks C (V g) (A g)).ordinary ≠ 0 →
    AnalyticAt ℂ (fun z => packet7C3WardTestedTerminalScalar D z L ω₁ ω₂ a₁ a₂ H) g := by
  intro c V A C hRead hVac
  let sub := (substitute (m := irDim c L)).toLinearMap.toContinuousLinearMap
  let wick := (partialWick C).toContinuousLinearMap
  let W (z : ℂ) := expTrunc (substitute (V z))
  let left (z : ℂ) := substitute (A z).1
  let right (z : ℂ) := substitute (A z).2.1
  let mixed (z : ℂ) := substitute (A z).2.2
  have hV : AnalyticAt ℂ (fun z => substitute (V z)) g :=
    (sub.analyticAt _).comp (finiteHolomorphy_of_basis fun i => (hRead ((basis _).coord i)).1)
  have hLeft : AnalyticAt ℂ left g :=
    (sub.analyticAt _).comp (finiteHolomorphy_of_basis fun i => (hRead ((basis _).coord i)).2.1)
  have hRight : AnalyticAt ℂ right g :=
    (sub.analyticAt _).comp (finiteHolomorphy_of_basis fun i => (hRead ((basis _).coord i)).2.2.1)
  have hMixed : AnalyticAt ℂ mixed g :=
    (sub.analyticAt _).comp (finiteHolomorphy_of_basis fun i => (hRead ((basis _).coord i)).2.2.2)
  have hW : AnalyticAt ℂ W g := by
    unfold W expTrunc
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      finiteHolomorphy_smul (analyticAt_const (v := (k.factorial : ℂ)⁻¹)) (hV.fun_pow k)
  let vacuum (z : ℂ) := partialWick C (W z)
  let s (z : ℂ) := scalarPart (vacuum z)
  have hOrd : AnalyticAt ℂ vacuum g := (wick.analyticAt _).comp hW
  have hInv : AnalyticAt ℂ (fun z => (s z)⁻¹) g := (finiteHolomorphy_read hOrd scalarPart).inv hVac
  have hNorm := (analyticAt_const (v := (1 : Alg (irDim c L)))).sub (finiteHolomorphy_smul hInv hOrd)
  let I (z : ℂ) := (s z)⁻¹ • ∑ k ∈ Finset.range (4 * irDim c L + 1),
    (1 - (s z)⁻¹ • vacuum z)^k
  have hI : AnalyticAt ℂ I g :=
    finiteHolomorphy_smul hInv (Finset.analyticAt_fun_sum _ fun k _ => hNorm.fun_pow k)
  have hL := (wick.analyticAt _).comp (hW.fun_mul hLeft)
  have hR := (wick.analyticAt _).comp (hW.fun_mul hRight)
  have hM := (wick.analyticAt _).comp (hW.fun_mul (hMixed.add (hLeft.fun_mul hRight)))
  exact finiteHolomorphy_read ((hI.fun_mul hM).sub
    ((hI.fun_mul hL).fun_mul (hI.fun_mul hR))) scalarPart

end TiltedIsing.Impl.Reference.Packet7R1
