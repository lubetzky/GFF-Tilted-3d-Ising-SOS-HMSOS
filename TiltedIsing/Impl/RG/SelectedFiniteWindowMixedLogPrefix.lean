-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMixedSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedVacuumGuard
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLogOrder
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # The mixed prepared step on a nonzero vacuum prefix -/

public section

open Filter MeasureTheory Metric
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Shared-vertex and distinct-vertex allocations in the actual mixed
logarithmic order require the nonzero incoming vacuum prefix. The
signed cumulants keep their factorial and the same prepared jets. -/
theorem packet8_finiteWindowPreparedLogOrder_mixedDerivative_allocations_of_vacuumPrefix
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j k : ℕ)
    (hVac : ∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0)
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
    have h := packet9PilotAmplitudeHistory_algCoordsAnalytic_of_vacuumPrefix w g J j
      (fun d hd => hVac d hd.le) u
    rw [← hα0] at h
    exact h.comp hα
  have hv : scalarPart (V 0) ≠ 0 := by
    dsimp only [V]
    rw [hα0]
    exact hVac j le_rfl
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

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The grouped mixed successor uses the nonzero incoming vacuum
prefix and the analytic log-order bounds at the current step. These
are enough for the signed prepared transfer read of the divided rows. -/
theorem finiteWindowGroupedMixedSuccessor_hasSum_of_incoming_and_vacuumPrefix
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : Fin 2 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
    (hPrefix : ∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
    let L (r : ℕ) (t : Fin 2 → ℂ) := b.coord u (stepLogCoefficient C (substitute (X t)) (r+1))
    let alloc {r : ℕ} (v : Fin (r+1) × Fin (r+1)) : Fin 2 → Fin (r+1) := ![v.2,v.1]
    let K (p : Σ r, FiniteWindowMixedCutIndex r) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let d (p : Σ r, FiniteWindowMixedCutIndex r) :=
      (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.2.1 i).2)
    let ν (p : Σ r, FiniteWindowMixedCutIndex r) :=
      finiteWindowGroupedCutMeasure w g j U col (alloc p.2.1) p.2.2.1 p.2.2.2
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ A, b.coord u (Q' A) = b.coord u A) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 2 → IsFiniteMeasure (U f n β χ).variation) →
    (∀ r i l h v, HasSum (fun p => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (alloc (i,l)) h p)))
      (b.coord v (Q (finiteWindowGroupedMixedVertex (r+1) X i l h)))) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute
      (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    nativeJetFamilyMass (fun p => (K p).degree) T κ ρ R R d ν < ⊤ →
    HasSum (fun p => b.coord u (finiteWindowTransferWord w (K p).colors (d p) q
      ((1+z')⁻¹ ^ ((K p).degree/2) • ν p)))
      (gmt20MixedDerivative (fun t => b.coord u (Q'
        (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1))))))) := by
  intro c T P z z' C b Q Q' V X L alloc K d ν
    hNeutral hMask hV hRows hLog hMass
  obtain ⟨τ,hτ,E,hE,hVac,hEnvelope⟩ :=
    finiteWindowPreparedDividedLogOrder_ballEnvelope_of_zeroVacuumSummable_and_vacuumPrefix
      w g J a j hPrefix hLog
  have hc : 0 < c := by
    have hh := packet7InitialRadius_half_pos w.D
    change 0 < c/2 at hh
    linarith
  have hMask₀ (A : Alg (irDim c w.L)) : b.coord u (Q A) = b.coord u A := by
    rw [← hMask (Q A)]
    change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
      (nativeReceivingLowModeProjection c w.L j A)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
  let I := Σ r, FiniteWindowMixedCutIndex r
  letI (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR
      (K p).degree_pos (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hMass)
  have hDirs (p : I) (l : Fin (K p).degree) : (d p l).length ≤ 2 :=
    PlaneContract.selectedPlaneDirections_length_le_two
      ((p.2.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  have hEach (r : ℕ) (i l : Fin (r+1)) :
      finiteWindowGroupedCutMass w g j κ ρ R R U col (alloc (i,l)) < ⊤ := by
    have h : (∑' n, ∑' p : FiniteWindowMixedCutIndex n,
        nativeJetMass T κ ρ R R (d ⟨n,p⟩) (ν ⟨n,p⟩)) < ⊤ := by
      unfold nativeJetFamilyMass at hMass
      rwa [ENNReal.tsum_sigma'] at hMass
    have hr := (ENNReal.le_tsum r).trans_lt h
    unfold FiniteWindowMixedCutIndex at hr
    rw [ENNReal.tsum_sigma'] at hr
    exact (ENNReal.le_tsum (i,l)).trans_lt hr
  have hOrder (r : ℕ) : HasSum (fun p : FiniteWindowMixedCutIndex r =>
      b.coord u (finiteWindowTransferWord w (K ⟨r,p⟩).colors (d ⟨r,p⟩) q (ν ⟨r,p⟩)))
      (gmt20MixedDerivative (L r)) := by
    have h := finiteWindowGroupedMixedAllocation_hasSum_of_incoming w g j κ ρ R hκ hρ hR U col q
      u hu (finiteWindowGroupedMixedVertex (r+1) X) hNeutral hMask₀ hV (hRows r) (hEach r)
    have he := packet8_finiteWindowPreparedLogOrder_mixedDerivative_allocations_of_vacuumPrefix w g
      J a j (r+1) hPrefix (b.coord u)
    exact he.symm ▸ h
  exact finiteWindowMixedPreparedRows_hasSum_of_logOrders w g J a j q u hu κ ρ R hκ hρ hR
    τ hτ (E u) (hE u) (I := FiniteWindowMixedCutIndex) (fun p : I => (K p).degree)
    (fun p => (K p).colors) d ν hMask hVac (fun r => (hEnvelope r u).1)
    (fun r => (hEnvelope r u).2) hDirs hMass hOrder

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
