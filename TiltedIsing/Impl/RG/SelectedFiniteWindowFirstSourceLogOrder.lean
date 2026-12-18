-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLogOrder
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLeibniz
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLogOrder
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge

/-! # First-source allocation in the finite-window logarithm -/

public section

open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The first derivative of a finite-window log order inserts the
prepared one-source coefficient at exactly one vertex. The other inputs
are the ordinary prepared coefficients at the same incoming ratio. -/
theorem packet8_finiteWindowPreparedLogOrder_firstDerivative_allocations
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j k : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ) (s : Fin 2) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    let U (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j))
    let b := basis (irDim c w.L)
    let d := ∑ u, (fderiv ℂ (fun t => b.coord u (U t)) 0 (Pi.single s 1)) • b u
    let A (_ : Fin k) := U 0
    fderiv ℂ (fun t => read (stepLogCoefficient C (substitute (U t)) k)) 0 (Pi.single s 1) =
      ∑ i : Fin k, (k.factorial : ℂ)⁻¹ *
        read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun h => splitAlg (substitute (Function.update A i d h))))) := by
  classical
  intro c P z C U b d A
  let X (t : Fin 2 → ℂ) := b.equivFun (U t)
  let α (t : Fin 2 → ℂ) (i : Fin 2) (e : PilotEntry w) := t i * a i e
  have hα : AnalyticAt ℂ α 0 := AnalyticAt.pi fun i => AnalyticAt.pi fun e =>
    ((ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).mul analyticAt_const
  have hα0 : α 0 = 0 := by
    ext i e
    simp [α]
  let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (α t) j
  have hV : Packet9FiniteWindowAlgCoordsAnalytic V 0 := fun u => by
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
  have hD : b.equivFun.symm (fderiv ℂ X 0 (Pi.single s 1)) = d := by
    rw [b.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun u _ => congrArg (· • b u)
      (fderiv_direction_coord X hX.differentiableAt (Pi.single s 1) u)
  simp_rw [hOrd]
  rw [multilinear_fderiv_apply M (fun _ => X) 0 (Pi.single s 1) (fun _ => hX.differentiableAt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change M₀ _ = _
  rw [hM₀]
  let readTuple (Z : Fin k → Alg (irDim c w.L)) := (k.factorial : ℂ)⁻¹ *
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun h => splitAlg (substitute (Z h)))))
  apply congrArg readTuple
  change (fun h => b.equivFun.symm
    (Function.update (fun _ => X 0) i (fderiv ℂ X 0 (Pi.single s 1)) h)) =
      Function.update A i d
  rw [map_update_const, hD]
  simp only [X, LinearEquiv.symm_apply_apply, A]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
