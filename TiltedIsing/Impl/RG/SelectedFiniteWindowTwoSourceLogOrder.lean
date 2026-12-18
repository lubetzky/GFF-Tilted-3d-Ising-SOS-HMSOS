-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLeibniz
public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # Allocations in the actual finite-window logarithmic order -/

public section

open Filter
open scoped BigOperators SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem fderiv_direction_coord {I : Type*} [Fintype I]
    (X : (Fin 2 → ℂ) → I → ℂ) {t : Fin 2 → ℂ} (hX : DifferentiableAt ℂ X t)
    (v : Fin 2 → ℂ) (s : I) :
    fderiv ℂ X t v s = fderiv ℂ (fun t => X t s) t v := by
  rw [fderiv_apply hX]
  rfl

private theorem mixed_direction_coord {I : Type*} [Fintype I]
    (X : (Fin 2 → ℂ) → I → ℂ) (hX : AnalyticAt ℂ X 0) (s : I) :
    fderiv ℂ (fun t => fderiv ℂ X t (Pi.single 1 1)) 0 (Pi.single 0 1) s =
      gmt20MixedDerivative (fun t => X t s) := by
  let u : Fin 2 → ℂ := Pi.single 0 1
  let v : Fin 2 → ℂ := Pi.single 1 1
  let f (t : Fin 2 → ℂ) := X t s
  have hf : AnalyticAt ℂ f 0 := (analyticAt_pi_iff.mp hX) s
  have hNear : (fun t => fderiv ℂ X t v s) =ᶠ[𝓝 0] fun t => fderiv ℂ f t v := by
    filter_upwards [hX.eventually_analyticAt] with t ht
    exact fderiv_direction_coord X ht.differentiableAt v s
  have hDiff : DifferentiableAt ℂ (fun t => fderiv ℂ X t v) 0 :=
    hX.fderiv.differentiableAt.clm_apply (differentiableAt_const v)
  change fderiv ℂ (fun t => fderiv ℂ X t v) 0 u s = gmt20MixedDerivative f
  rw [fderiv_direction_coord _ hDiff u s, hNear.fderiv_eq, gmt20MixedDerivative,
    iteratedFDeriv_two_apply, fderiv_clm_apply hf.fderiv.differentiableAt (differentiableAt_const v)]
  simp [u, v]

private theorem map_update_const {I Q E : Type*} [DecidableEq I]
    (f : Q → E) (A : I → Q) (i : I) (x : Q) :
    (fun h => f (Function.update A i x h)) = Function.update (fun h => f (A h)) i (f x) := by
  funext j
  by_cases h : j = i <;> simp [Function.update_apply, h]

/-- For any fixed transfer filter on the amplitude entries, the two
source derivatives of an actual finite-window logarithmic order
are the sum of its shared-vertex and distinct-vertex allocations. The
prepared vertex uses the incoming ratio and the calibrated history of
this window, and the order keeps its logarithmic factorial. -/
theorem packet8_finiteWindowPreparedLogOrder_mixedDerivative_allocations
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j k : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let U (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j))
    let b := basis (irDim c w.L)
    let d (i : Fin 2) := ∑ u, (fderiv ℂ (fun t => b.coord u (U t)) 0 (Pi.single i 1)) • b u
    let m := ∑ u, gmt20MixedDerivative (fun t => b.coord u (U t)) • b u
    let A (_ : Fin k) := U 0
    let Y (i l : Fin k) := if l = i then Function.update A i m
      else Function.update (Function.update A i (d 1)) l (d 0)
    gmt20MixedDerivative (fun t => read (stepLogCoefficient C (substitute (U t)) k)) =
      ∑ i : Fin k, ∑ l : Fin k, (k.factorial : ℂ)⁻¹ *
        read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun h => splitAlg (substitute (Y i l h))))) := by
  classical
  intro c P z C U b d m A Y
  let X (t : Fin 2 → ℂ) := b.equivFun (U t)
  let α (t : Fin 2 → ℂ) (i : Fin 2) (e : PilotEntry w) := t i * a i e
  have hα : AnalyticAt ℂ α 0 := AnalyticAt.pi fun i => AnalyticAt.pi fun e =>
    ((ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).mul analyticAt_const
  have hα0 : α 0 = 0 := by
    ext i e
    simp [α]
  let V := fun t => packet9PilotAmplitudeHistory w g J (α t) j
  have hV : Packet9FiniteWindowAlgCoordsAnalytic V 0 := by
    intro u
    have h := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj.le u
    rw [← hα0] at h
    exact h.comp hα
  have hv : scalarPart (V 0) ≠ 0 := by
    dsimp only [V]
    rw [hα0]
    exact packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj.le
  let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
    (z * Complex.I * P.sqrtDisc, -z * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  have hU : Packet9FiniteWindowAlgCoordsAnalytic U 0 := by
    have h := packet9PilotCoordsLinearMap (rescaleEven (1 + z)⁻¹)
      (packet9PilotCoordsAdd (packet9PilotCoordsLogNormalized hV hv) (packet9PilotCoordsConst (-K) _))
    simpa [gmt20NativeShellInput, U, V, α, K, sub_eq_add_neg, map_sub] using h
  have hX : AnalyticAt ℂ X 0 := AnalyticAt.pi hU
  let Q := Finset (Fin (4 * irDim c w.L)) → ℂ
  let M₀ : MultilinearMap ℂ (fun _ : Fin k => Q) ℂ := (k.factorial : ℂ)⁻¹ •
    (centeredCumulantTest (Matrix.diagonal C) read).compLinearMap (fun _ => b.equivFun.symm.toLinearMap)
  have hM₀ (Z : Fin k → Q) :
      M₀ Z = (k.factorial : ℂ)⁻¹ * read (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun h => splitAlg (substitute (b.equivFun.symm (Z h)))))) := by
    simp only [M₀, smul_apply, smul_eq_mul, MultilinearMap.compLinearMap_apply,
      LinearEquiv.coe_coe, centeredCumulantTest_apply]
  have hContinuous : Continuous M₀ := by
    let e := Pi.basisFun ℂ (Finset (Fin (4 * irDim c w.L)))
    have hExpand (Z : Fin k → Q) : M₀ Z =
        ∑ p : Fin k → Finset (Fin (4 * irDim c w.L)), (∏ i, Z i (p i)) • M₀ (fun i => e (p i)) := by
      conv_lhs => rw [← funext (fun i : Fin k => e.sum_repr (Z i))]
      simp only [M₀.map_sum, M₀.map_smul_univ]
      rfl
    change Continuous (fun Z : Fin k → Q => M₀ Z)
    rw [funext hExpand]
    refine continuous_finsetSum _ fun p _ => ?_
    have hProd : Continuous (fun Z : Fin k → Q => ∏ i, Z i (p i)) :=
      continuous_finsetProd Finset.univ fun i _ => (continuous_apply (p i)).comp (continuous_apply i)
    simpa only [smul_eq_mul] using hProd.mul_const (M₀ (fun i => e (p i)))
  let M : ContinuousMultilinearMap ℂ (fun _ : Fin k => Q) ℂ := ⟨M₀, hContinuous⟩
  have hOrd (t : Fin 2 → ℂ) : read (stepLogCoefficient C (substitute (U t)) k) =
      M (fun _ => X t) := by
    rw [stepLogCoefficient_eq_cumulant]
    change _ = M₀ (fun _ => X t)
    simp only [hM₀, X, LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
  simp_rw [hOrd]
  have hD (i : Fin 2) : b.equivFun.symm (fderiv ℂ X 0 (Pi.single i 1)) = d i := by
    rw [b.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun s _ => congrArg (· • b s)
      (fderiv_direction_coord X hX.differentiableAt (Pi.single i 1) s)
  have hMixed : b.equivFun.symm (fderiv ℂ (fun t => fderiv ℂ X t (Pi.single 1 1)) 0 (Pi.single 0 1)) = m := by
    rw [b.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun s _ => congrArg (· • b s) (mixed_direction_coord X hX s)
  have h := packet8_twoSource_multilinear_mixedDerivative M (fun _ => X) (fun _ => hX)
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  change M₀ _ = _
  rw [hM₀]
  let readTuple (Z : Fin k → Alg (irDim c w.L)) := (k.factorial : ℂ)⁻¹ *
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun h => splitAlg (substitute (Z h)))))
  apply congrArg readTuple
  change (fun h => b.equivFun.symm ((if l = i then
      Function.update (fun _ => X 0) i (fderiv ℂ (fun t => fderiv ℂ X t (Pi.single 1 1)) 0 (Pi.single 0 1))
    else Function.update (Function.update (fun _ => X 0) i (fderiv ℂ X 0 (Pi.single 1 1)))
      l (fderiv ℂ X 0 (Pi.single 0 1))) h)) = Y i l
  by_cases hli : l = i
  · rw [ite_eq_left hli, map_update_const, hMixed]
    simp only [X, LinearEquiv.symm_apply_apply, Y, A, ite_eq_left hli]
  · rw [ite_eq_right hli, map_update_const, map_update_const, hD 0, hD 1]
    simp only [X, LinearEquiv.symm_apply_apply, Y, A, ite_eq_right hli]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
