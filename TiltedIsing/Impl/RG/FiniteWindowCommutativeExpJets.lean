-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexHistoryParity
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Mixed exponential jets in a commutative Banach algebra

This is the abstract chain-rule identity used before specializing to the center of the finite
exterior algebra. The mixed term retains both the one-block second derivative and the product of
the two first derivatives (§5.7.1 [`sec:sharp-source-flow`]). -/

@[expose] public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The mixed second derivative of an exponential in a commutative complex Banach algebra is the
exponential times the one-block second derivative plus the product of the two first derivatives. -/
theorem comm_exp_jets {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (u : (Fin 2 → ℂ) → B) (hu : AnalyticAt ℂ u 0) :
    iteratedFDeriv ℂ 2 (fun t => NormedSpace.exp (u t)) 0
        (fun i : Fin 2 => Pi.single i (1 : ℂ)) =
      NormedSpace.exp (u 0) *
        (iteratedFDeriv ℂ 2 u 0 (fun i : Fin 2 => Pi.single i (1 : ℂ)) +
          fderiv ℂ u 0 (Pi.single 0 (1 : ℂ)) * fderiv ℂ u 0 (Pi.single 1 (1 : ℂ))) := by
  let v : Fin 2 → (Fin 2 → ℂ) := fun i => Pi.single i (1 : ℂ)
  let E : (Fin 2 → ℂ) → B := fun t => NormedSpace.exp (u t)
  let F : (Fin 2 → ℂ) → B := fun t => fderiv ℂ u t (v 1)
  let G : (Fin 2 → ℂ) → B := fun t => fderiv ℂ E t (v 1)
  let H : (Fin 2 → ℂ) → B := fun t => E t * F t
  have hu2 : ContDiffAt ℂ 2 u 0 := hu.contDiffAt
  have huDeriv : ContDiffAt ℂ 1 (fderiv ℂ u) 0 :=
    hu2.fderiv_right (by norm_num)
  have hF : ContDiffAt ℂ 1 F 0 := by
    change ContDiffAt ℂ 1
      ((ContinuousLinearMap.apply ℂ B (v 1)) ∘ fun t => fderiv ℂ u t) 0
    exact ContDiffAt.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℂ B (v 1)) huDeriv
  have hEanalytic : AnalyticAt ℂ E 0 :=
    (NormedSpace.exp_analytic (u 0)).comp hu
  have hE2 : ContDiffAt ℂ 2 E 0 := hEanalytic.contDiffAt
  have hEDeriv : ContDiffAt ℂ 1 (fderiv ℂ E) 0 :=
    hE2.fderiv_right (by norm_num)
  have hG : ContDiffAt ℂ 1 G 0 := by
    change ContDiffAt ℂ 1
      ((ContinuousLinearMap.apply ℂ B (v 1)) ∘ fun t => fderiv ℂ E t) 0
    exact ContDiffAt.continuousLinearMap_comp
      (ContinuousLinearMap.apply ℂ B (v 1)) hEDeriv
  have hchain (t : Fin 2 → ℂ) (i : Fin 2) (ht : DifferentiableAt ℂ u t) :
      fderiv ℂ E t (v i) = NormedSpace.exp (u t) * fderiv ℂ u t (v i) := by
    have hcomp := HasFDerivAt.comp t (hasFDerivAt_exp (x := u t)) ht.hasFDerivAt
    have hfd : fderiv ℂ E t =
        ((NormedSpace.exp (u t)) • (1 : B →L[ℂ] B)) ∘L fderiv ℂ u t := hcomp.fderiv
    rw [hfd]
    simp [smul_eq_mul]
  obtain ⟨R, hR, hAnalytic⟩ := hu.exists_ball_analyticOnNhd
  have hball : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0, t ∈ Metric.ball 0 R :=
    Metric.ball_mem_nhds 0 hR
  have hEq : G =ᶠ[𝓝 0] H := hball.mono fun t ht => by
    have hdiff := (hAnalytic t ht).differentiableAt
    simpa [G, H, E, F, v] using hchain t 1 hdiff
  have hDerivEq : fderiv ℂ G 0 (v 0) = fderiv ℂ H 0 (v 0) :=
    congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] B => L (v 0)) hEq.fderiv_eq
  have hGsecond : fderiv ℂ G 0 (v 0) = iteratedFDeriv ℂ 2 E 0 v := by
    let eval := ContinuousLinearMap.apply ℂ B (v 1)
    have heval : HasFDerivAt eval eval (fderiv ℂ E 0) := eval.hasFDerivAt
    have hcomp := HasFDerivAt.comp 0 heval
      (hEDeriv.differentiableAt (by norm_num)).hasFDerivAt
    simpa [G, eval, v, Function.comp_def, iteratedFDeriv_two_apply] using
      congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] B => L (v 0)) hcomp.fderiv
  have hUsecond : fderiv ℂ F 0 (v 0) = iteratedFDeriv ℂ 2 u 0 v := by
    let eval := ContinuousLinearMap.apply ℂ B (v 1)
    have heval : HasFDerivAt eval eval (fderiv ℂ u 0) := eval.hasFDerivAt
    have hcomp := HasFDerivAt.comp 0 heval
      (huDeriv.differentiableAt (by norm_num)).hasFDerivAt
    simpa [F, eval, v, Function.comp_def, iteratedFDeriv_two_apply] using
      congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] B => L (v 0)) hcomp.fderiv
  have hExpDeriv : HasFDerivAt E
      (((NormedSpace.exp (u 0)) • (1 : B →L[ℂ] B)) ∘L fderiv ℂ u 0) 0 :=
    HasFDerivAt.comp 0 (hasFDerivAt_exp (x := u 0))
      (hu2.differentiableAt (by norm_num)).hasFDerivAt
  have hProd : HasFDerivAt H
      (E 0 • fderiv ℂ F 0 + F 0 •
        (((NormedSpace.exp (u 0)) • (1 : B →L[ℂ] B)) ∘L fderiv ℂ u 0)) 0 :=
    hExpDeriv.mul (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hProdEval : fderiv ℂ H 0 (v 0) =
      E 0 * fderiv ℂ F 0 (v 0) + F 0 * fderiv ℂ E 0 (v 0) := by
    simpa [H, smul_eq_mul, hExpDeriv.fderiv] using
      congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] B => L (v 0)) hProd.fderiv
  calc
    iteratedFDeriv ℂ 2 E 0 v = fderiv ℂ G 0 (v 0) := hGsecond.symm
    _ = fderiv ℂ H 0 (v 0) := hDerivEq
    _ = NormedSpace.exp (u 0) *
          (iteratedFDeriv ℂ 2 u 0 v +
            fderiv ℂ u 0 (v 0) * fderiv ℂ u 0 (v 1)) := by
      rw [hProdEval, hUsecond, hchain 0 0 (hu2.differentiableAt (by norm_num))]
      dsimp [E, F]
      ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
