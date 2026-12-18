-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SignedReferenceShells
import all TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Source analyticity through the finite-period signed shell recursion -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock GMT20Parameters

attribute [local instance] finiteHolomorphyFinite finiteHolomorphyRing finiteHolomorphyAlgebra
  finiteHolomorphyAddGroup finiteHolomorphySMul

/-- At fixed period and coupling, analytic source coordinates of the UV-limit potential propagate
to every scalar shell whose zero-source vacuum and preceding zero-source vacua are nonzero.
The argument works for any number of source amplitudes. -/
theorem gmt20SignedShellScalar_analyticAt_of_uvCoords_and_vacua
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (z : ℕ → ℂ)
    {m : ℕ} (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (j : ℕ)
    (hUV : ∀ S, AnalyticAt ℂ (fun t =>
      (basis (irDim c L)).coord S (gmt20SignedUVPotential P χUV c v u Jhat L t)) 0)
    (hVac : ∀ k ≤ j, scalarPart (partialWick (P.shellCovariance c L k (z k))
      (expTrunc (substitute (gmt20NativeShellInput P c L (z k)
        (gmt20SignedPotential P χUV c v u z Jhat k L 0))))) ≠ 0) :
    AnalyticAt ℂ (gmt20SignedShellScalar P χUV c v u z Jhat j L) 0 := by
  let V (k : ℕ) := gmt20SignedPotential P χUV c v u z Jhat k L
  let U (k : ℕ) t := gmt20NativeShellInput P c L (z k) (V k t)
  let Y (k : ℕ) t := partialWick (P.shellCovariance c L k (z k))
    (expTrunc (substitute (U k t)))
  let lift₀ := (Algebra.linearMap ℂ (Alg (irDim c L))).toContinuousLinearMap
  let read₀ := (scalarPart (m := irDim c L)).toContinuousLinearMap
  have analyticSmul {a : (Fin m → ℂ) → ℂ} {W : (Fin m → ℂ) → Alg (irDim c L)}
      (ha : AnalyticAt ℂ a 0) (hW : AnalyticAt ℂ W 0) :
      AnalyticAt ℂ (fun t => a t • W t) 0 := by
    simp only [Algebra.smul_def]
    exact ((lift₀.analyticAt _).comp ha).fun_mul hW
  have prepared (k : ℕ) (hV : AnalyticAt ℂ (V k) 0) : AnalyticAt ℂ (U k) 0 := by
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z k * Complex.I * P.sqrtDisc, -z k * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let R := (rescaleEven (m := irDim c L) (1 + z k)⁻¹).toContinuousLinearMap
    change AnalyticAt ℂ (fun t => R (V k t - K)) 0
    exact (R.analyticAt _).comp (hV.sub analyticAt_const)
  have weight (k : ℕ) (hU : AnalyticAt ℂ (U k) 0) : AnalyticAt ℂ (Y k) 0 := by
    let S := (substitute (m := irDim c L)).toLinearMap.toContinuousLinearMap
    let W := (partialWick (P.shellCovariance c L k (z k))).toContinuousLinearMap
    have hSub : AnalyticAt ℂ (fun t => S (U k t)) 0 := (S.analyticAt _).comp hU
    apply (W.analyticAt _).comp
    change AnalyticAt ℂ (fun t => expTrunc (S (U k t))) 0
    unfold expTrunc
    exact Finset.analyticAt_fun_sum _ fun n _ =>
      analyticSmul analyticAt_const (hSub.fun_pow n)
  have hV : ∀ k ≤ j, AnalyticAt ℂ (V k) 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : V 0 = fun t => ∑ S, (basis (irDim c L)).coord S (V 0 t) •
          basis (irDim c L) S :=
        funext fun t => ((basis _).sum_repr (V 0 t)).symm
      rw [he]
      apply Finset.analyticAt_fun_sum
      intro S _
      have hcoord : AnalyticAt ℂ (fun t => (basis (irDim c L)).coord S (V 0 t)) 0 := hUV S
      exact analyticSmul hcoord analyticAt_const
    | succ k ih =>
      intro hk
      have hY := weight k (prepared k (ih ((Nat.le_succ k).trans hk)))
      have hY₀ : AnalyticAt ℂ (fun t => scalarPart (Y k t)) 0 :=
        (read₀.analyticAt _).comp hY
      have hInv := hY₀.inv (hVac k ((Nat.le_succ k).trans hk))
      have hNorm : AnalyticAt ℂ (fun t => (scalarPart (Y k t))⁻¹ • Y k t - 1) 0 :=
        (analyticSmul hInv hY).sub analyticAt_const
      change AnalyticAt ℂ (fun t => logNormalized (Y k t)) 0
      unfold logNormalized
      exact Finset.analyticAt_fun_sum _ fun n _ =>
        analyticSmul analyticAt_const (hNorm.fun_pow (n + 1))
  have hU := prepared j (hV j le_rfl)
  have hY := weight j hU
  have hY₀ : AnalyticAt ℂ (fun t => scalarPart (Y j t)) 0 := (read₀.analyticAt _).comp hY
  have hVac₀ : scalarPart (Y j 0) ≠ 0 := hVac j le_rfl
  have hRatio := hY₀.div (analyticAt_const (v := scalarPart (Y j 0))) hVac₀
  have hLog : AnalyticAt ℂ
      (fun t => Complex.log (scalarPart (Y j t) / scalarPart (Y j 0))) 0 :=
    hRatio.clog (by simp [div_self hVac₀, Complex.one_mem_slitPlane])
  exact hLog.sub ((read₀.analyticAt _).comp hU)

end TiltedIsing.Impl.Reference
