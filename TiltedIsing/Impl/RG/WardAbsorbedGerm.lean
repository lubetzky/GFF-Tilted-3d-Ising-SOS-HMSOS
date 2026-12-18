-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsorbedDerivative
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # The analytic and scalar-free germs of the absorbed Ward step -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1 GMT20Parameters

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

/-- The next signed action has an analytic source germ and zero scalar
part near the origin when the ordinary absorbing vacuum is nonzero. -/
theorem packet8WardAbsorbed_germ_of_analyticAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : GMT20Parameters) (c L : ℝ) (z : ℂ) (C : Fin (irDim c L) → ℂ)
    (V : E → Alg (irDim c L)) (hV : AnalyticAt ℂ V 0)
    (hVac : scalarPart (partialWick C
      (expTrunc (substitute (gmt20NativeShellInput P c L z (V 0))))) ≠ 0) :
    let U t := gmt20NativeShellInput P c L z (V t)
    let Y t := partialWick C (expTrunc (substitute (U t)))
    AnalyticAt ℂ (fun t => logNormalized (Y t)) 0 ∧
      ∀ᶠ t in 𝓝 (0 : E), scalarPart (logNormalized (Y t)) = 0 := by
  intro U Y
  let R := (rescaleEven (m := irDim c L) (1 + z)⁻¹).toContinuousLinearMap
  let Q := (partialWick C).toContinuousLinearMap
  let T := (substitute (m := irDim c L)).toLinearMap.toContinuousLinearMap
  let read₀ := (scalarPart (m := irDim c L)).toContinuousLinearMap
  let lift₀ := (Algebra.linearMap ℂ (Alg (irDim c L))).toContinuousLinearMap
  have hSmul {a : E → ℂ} {W : E → Alg (irDim c L)}
      (ha : AnalyticAt ℂ a 0) (hW : AnalyticAt ℂ W 0) :
      AnalyticAt ℂ (fun t => a t • W t) 0 := by
    simp only [Algebra.smul_def]
    exact ((lift₀.analyticAt _).comp ha).fun_mul hW
  have hU : AnalyticAt ℂ U 0 :=
    (R.analyticAt _).comp (hV.sub analyticAt_const)
  have hSub : AnalyticAt ℂ (fun t => T (U t)) 0 := (T.analyticAt _).comp hU
  have hY : AnalyticAt ℂ Y 0 := by
    apply (Q.analyticAt _).comp
    change AnalyticAt ℂ (fun t => expTrunc (T (U t))) 0
    unfold expTrunc
    exact Finset.analyticAt_fun_sum _ fun n _ => hSmul analyticAt_const (hSub.fun_pow n)
  have hRead : AnalyticAt ℂ (fun t => read₀ (Y t)) 0 := (read₀.analyticAt _).comp hY
  have hInv := hRead.inv hVac
  have hNorm : AnalyticAt ℂ (fun t => (scalarPart (Y t))⁻¹ • Y t - 1) 0 :=
    (hSmul hInv hY).sub analyticAt_const
  refine ⟨?_, (hRead.continuousAt.eventually_ne hVac).mono fun t ht => scalarPart_logNormalized ht⟩
  unfold logNormalized
  exact Finset.analyticAt_fun_sum _ fun n _ =>
    hSmul analyticAt_const (hNorm.fun_pow (n + 1))

end TiltedIsing.Impl.RG.Weak51
