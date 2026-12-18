-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTaylorAllocation
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Ordered source allocations in an arbitrary mixed logarithmic derivative -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Transfer
open Packet7R1 TwoBlock

/-- Differentiating a finite multilinear read assigns every ordered derivative direction to
one argument. Each argument takes its own iterated derivative in the original label order. -/
theorem iteratedFDeriv_multilinear_apply_eq_allocations
    {X Y I K : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [Fintype I] [DecidableEq I] [Fintype K]
    (B : Module.Basis K ℂ Y) (M : MultilinearMap ℂ (fun _ : I => Y) ℂ)
    (F : I → X → Y) {x : X} (hF : ∀ i a, AnalyticAt ℂ (fun t => B.coord a (F i t)) x)
    {m : ℕ} (v : Fin m → X) :
    let A (owner : Fin m → I) (i : I) :=
      ∑ a : K, (iteratedFDeriv ℂ (hmsosSampledShell_allocatedDirections owner v i).length
        (fun t => B.coord a (F i t)) x (hmsosSampledShell_allocatedDirections owner v i).get) • B a
    iteratedFDeriv ℂ m (fun t => M (fun i => F i t)) x v = ∑ owner : Fin m → I, M (A owner) := by
  classical
  intro A
  let k (a : I → K) := M (B ∘ a)
  let f (a : I → K) (i : I) (t : X) := B.coord (a i) (F i t)
  let row (a : I → K) (t : X) := k a * ∏ i, f a i t
  have hExpand (u : I → Y) : M u = ∑ a : I → K, k a * ∏ i, B.coord (a i) (u i) := by
    have hu (i : I) : u i = ∑ a : K, B.coord a (u i) • B a := (B.sum_repr (u i)).symm
    conv_lhs => rw [show u = _ from funext hu]
    rw [M.map_sum]
    simp only [M.map_smul_univ, smul_eq_mul, k, Function.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hEq : (fun t => M (fun i => F i t)) = fun t => ∑ a, row a t := by
    funext t
    exact hExpand _
  have hProd (a : I → K) : AnalyticAt ℂ (fun t => ∏ i, f a i t) x :=
    Finset.univ.analyticAt_fun_prod (fun i _ => hF i (a i))
  have hRow (a : I → K) : AnalyticAt ℂ (row a) x := analyticAt_const.fun_mul (hProd a)
  rw [hEq, iteratedFDeriv_fun_sum_apply (fun a _ => (hRow a).contDiffAt)]
  simp only [ContinuousMultilinearMap.sum_apply]
  have hTerm (a : I → K) : iteratedFDeriv ℂ m (row a) x v =
      k a * ∑ owner : Fin m → I, ∏ i,
        iteratedFDeriv ℂ (hmsosSampledShell_allocatedDirections owner v i).length
          (f a i) x (hmsosSampledShell_allocatedDirections owner v i).get := by
    change iteratedFDeriv ℂ m (fun t => k a • ∏ i, f a i t) x v = _
    rw [iteratedFDeriv_const_smul_apply' (hProd a).contDiffAt,
      ContinuousMultilinearMap.smul_apply, smul_eq_mul,
      hmsosSampledShell_iteratedFDeriv_prod (f a) (fun i => hF i (a i)) v]
  simp_rw [hTerm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun owner _ => ?_
  rw [hExpand (A owner)]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    simp [f, A, Finsupp.single_apply, mul_ite, eq_comm]

/-- The actual scalar logarithmic order takes the mixed derivative by summing over the
allocations of its labelled insertions to Wick arguments. The connected-order factorial
appears once, in the original step coefficient. -/
theorem packet9_stepLog_mixedDerivative_eq_allocations
    {n m k : ℕ} (C : Fin n → ℂ) (U : (Fin m → ℂ) → Alg n)
    (read : Alg n →ₗ[ℂ] ℂ)
    (hU : ∀ a, AnalyticAt ℂ (fun t => (basis n).coord a (U t)) 0) :
    let v (i : Fin m) : Fin m → ℂ := Pi.single i (1 : ℂ)
    let A (owner : Fin m → Fin k) (i : Fin k) :=
      ∑ a, (iteratedFDeriv ℂ (hmsosSampledShell_allocatedDirections owner v i).length
        (fun t => (basis n).coord a (U t)) 0 (hmsosSampledShell_allocatedDirections owner v i).get) •
        basis n a
    gmt20MixedDerivative (fun t => read (stepLogCoefficient C (substitute (U t)) k)) =
      ∑ owner : Fin m → Fin k, (k.factorial : ℂ)⁻¹ *
        read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (A owner i))))) := by
  classical
  intro v A
  let M : MultilinearMap ℂ (fun _ : Fin k => Alg n) ℂ :=
    (k.factorial : ℂ)⁻¹ • centeredCumulantTest (Matrix.diagonal C) read
  have hM (Z : Fin k → Alg n) : M Z = (k.factorial : ℂ)⁻¹ *
      read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Z i))))) := by
    simp only [M, MultilinearMap.smul_apply, smul_eq_mul, centeredCumulantTest_apply]
  have hEq (t : Fin m → ℂ) : read (stepLogCoefficient C (substitute (U t)) k) = M (fun _ => U t) := by
    rw [stepLogCoefficient_eq_cumulant, hM]
    simp only [map_smul, smul_eq_mul]
  simp only [hEq, gmt20MixedDerivative]
  rw [iteratedFDeriv_multilinear_apply_eq_allocations (basis n) M (fun _ => U)
    (fun _ a => hU a) v]
  exact Finset.sum_congr rfl fun owner _ => hM (A owner)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
