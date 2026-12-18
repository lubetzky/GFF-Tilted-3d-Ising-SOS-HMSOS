-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedFirstSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedScalarEnvelope
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLeibniz
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTwoSourceLogOrder
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.RecursiveShellReadout
import TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # First marked prepared reads from a nonzero vacuum prefix -/

public section

open Filter MeasureTheory Metric
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The first derivative of a finite-window log order inserts the
prepared one-source coefficient at exactly one vertex. The other inputs
are the ordinary prepared coefficients at the same incoming ratio. -/
theorem packet8_finiteWindowPreparedLogOrder_firstDerivative_allocations_of_vacuumPrefix
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin 2 → PilotEntry w → ℂ) (j k : ℕ)
    (hVac : ∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0)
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
  have hV := packet9PilotAmplitudeHistory_algCoordsAnalytic_of_vacuumPrefix w g J j
    (fun d hd => hVac d hd.le)
  have hPrep := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hV (hVac j le_rfl)
  have hU (u) : AnalyticAt ℂ (fun t => b.coord u (U t)) 0 := by
    have h : AnalyticAt ℂ (fun A => b.coord u (gmt20NativeShellInput P c w.L z
        (logNormalized (packet9PilotAmplitudeHistory w g J A j)))) (α 0) :=
      hα0.symm ▸ hPrep u
    exact h.comp hα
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

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The raw one-mark logarithmic order is the signed sum over the marked
vertex and the positive retained cuts. Every term uses the same grouped
incoming table and the actual window covariance. -/
theorem finiteWindowGroupedFirstLogOrder_hasSum_of_incoming_and_vacuumPrefix
    (w : Window) (g : ℝ) (j r : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (q : Fin 1 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
    (hVac : ∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0)
    (s : Fin 2) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let z := zAt w g j
    let P := packet7C3Parameters w.D
    let C := P.shellCovariance c w.L j z
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e) j))
    let d := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
    let Y (i : Fin (r+1)) := Function.update (fun _ : Fin (r+1) => X 0) i d
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ V, b.coord u (Q V) = b.coord u V) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 1 → IsFiniteMeasure (U f n β χ).variation) →
    (∀ i h v, HasSum (fun p => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (fun _ => i) h p)))
        (b.coord v (Q (Y i h)))) →
    (∀ i, finiteWindowGroupedCutMass (r := r) w g j κ ρ R R U col (fun _ => i) < ⊤) →
    HasSum (fun p : Σ _ : Fin (r+1), FiniteWindowGroupedCutIndex r =>
      finiteWindowGroupedCutRead w g j U col q (fun _ => p.1) u p.2)
      (fderiv ℂ (fun t => b.coord u (stepLogCoefficient C (substitute (X t)) (r+1)))
        0 (Pi.single s 1)) := by
  intro c T z P C Q b X d Y hNeutral hMask hV hRows hMass
  let eval (i : Fin (r+1)) :=
    ((r+1).factorial : ℂ)⁻¹ * b.coord u (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun h => splitAlg (substitute (Y i h)))))
  rw [packet8_finiteWindowPreparedLogOrder_firstDerivative_allocations_of_vacuumPrefix w g J a j (r+1)
    hVac (b.coord u) s]
  change HasSum _ (∑ i, eval i)
  exact hasSum_sigma_finite _ eval fun i =>
    finiteWindowGroupedLogOrder_hasSum_of_incoming w g j κ ρ R R hκ hρ hR
      U col q (fun _ => i) u hu hNeutral hV (Y i) (hRows i) hMask (hMass i)

/-- The grouped cuts for a single ordered source give the signed Taylor
branches and restored contacts on the actual outgoing receiving mask. -/
theorem finiteWindowGroupedFirstSuccessor_hasSum_of_incoming_and_vacuumPrefix
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2*w.L)]
    (κ ρ R : ℝ) [Fact (0 < R*(packet7InitialRadius w.D / 2*w.L))]
    [Fact (0 < (R/2)*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 < κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (q : Fin 1 → ℤ × ℤ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
    (hVacPrefix : ∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0)
    (s : Fin 2) (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let ζ := 1 + zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e)
    let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
    let D := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
    let F (r : ℕ) (t : Fin 2 → ℂ) := ζ⁻¹ ^ (u.card/2) *
      b.coord u (stepLogCoefficient C (substitute (X t)) (r+1))
    let I := Σ r, FiniteWindowFirstCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let d (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.2.1 i).2)
    let ν (p : I) := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
    let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (d p)
      (K p).degree_even (K p).degree_pos (show 1 ≤ 2 by decide)
    let G := nativePositionTrimGeometryT T R hR
    let B := Σ p : I, (trim p).Branch ⊕ Unit
    let row (p : B) := finiteWindowOneMarkTrimBranch (trim p.1) G ζ (ν p.1) p.2
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
      ∏ l, finiteWindowTransferCharacter T x (q l)) →
    (∀ A, b.coord u (Q' A) = b.coord u A) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 1 → IsFiniteMeasure (U f n β χ).variation) →
    (∀ r (i h : Fin (r+1)) v, HasSum (fun p => b.coord v
      (Q (finiteWindowAllocatedTransferWord w U col q (fun _ => i) h p)))
      (b.coord v (Q (Function.update (fun _ : Fin (r+1) => X 0) i D h)))) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute
      (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    nativeJetFamilyMass (fun p => (K p).degree) T κ ρ R R d ν < ⊤ →
    nativeJetFamilyMass (fun p : B => (K p.1).degree) T κ ρ (R/2) (R/2)
      (fun p => (row p).1) (fun p => (row p).2) < ⊤ →
    HasSum (fun p : B => b.coord u (finiteWindowTransferWord w (K p.1).colors (row p).1 q (row p).2))
      (fderiv ℂ (fun t => b.coord u (Q' (gmt20NativeShellInput P c w.L (zAt w g (j+1))
        (logNormalized (V t (j+1)))))) 0 (Pi.single s 1)) := by
  intro c T P z ζ C b Q Q' V X D F I K d ν trim G B row
    hNeutral hMask hV hRows hLog hMass hBatch
  obtain ⟨τ,hτ,E,hE,hVac,hEnvelope⟩ :=
    finiteWindowPreparedDividedLogOrder_ballEnvelope_of_zeroVacuumSummable_and_vacuumPrefix
      w g J a j hVacPrefix hLog
  have hAn (r : ℕ) : AnalyticOnNhd ℂ (F r) (ball 0 τ) :=
    analyticOnNhd_const.mul (hEnvelope r u).1
  have hBound (r : ℕ) (t : Fin 2 → ℂ) (ht : t ∈ ball 0 τ) : ‖F r t‖ ≤ E u r :=
    (hEnvelope r u).2 t ht
  have hc : 0 < c := by
    have hh := packet7InitialRadius_half_pos w.D
    change 0 < c/2 at hh
    linarith
  have hMask₀ (A : Alg (irDim c w.L)) : b.coord u (Q A) = b.coord u A := by
    rw [← hMask (Q A)]
    change b.coord u (nativeReceivingLowModeProjection c w.L (j+1)
      (nativeReceivingLowModeProjection c w.L j A)) = _
    rw [nativeReceivingLowModeProjection_succ_apply c w.L hc j, hMask]
  let (p : I) : IsFiniteMeasure (ν p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ.le hρ hR
      (K p).degree_pos (d p) (ν p) ((ENNReal.le_tsum p).trans_lt hMass)
  have hDirs (p : I) (l : Fin (K p).degree) : (d p l).length ≤ 2 :=
    PlaneContract.selectedPlaneDirections_length_le_two
      ((p.2.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  have hPostDirs (p : B) (l : Fin (K p.1).degree) : ((row p).1 l).length ≤ 2 := by
    rcases p with ⟨p, t | t⟩
    · exact PlaneContract.receiverCap (trim p) (hDirs p) t l
    · simp [row, finiteWindowOneMarkTrimBranch]
  have hWeight (p : I) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν p).variation) < ⊤ := by
    have hp := (ENNReal.le_tsum p).trans_lt hMass
    change nativeJetMass T κ ρ R R (d p) (ν p) < ⊤ at hp
    rw [nativeJetMass] at hp
    exact ENNReal.lt_top_of_mul_ne_top_right hp.ne (by positivity)
  have hBranch (p : I) (t : (trim p).Branch) :
      IsFiniteMeasure ((trim p).measure G (ν p) t).variation :=
    NativePositionTrim.measure_isFiniteMeasure_T (trim p) t (K p).degree_pos T κ R hR hκ
      (ν p) (hWeight p)
  have hEach (r : ℕ) (i : Fin (r+1)) :
      finiteWindowGroupedCutMass w g j κ ρ R R U col (fun _ => i) < ⊤ := by
    have h : (∑' n, ∑' p : FiniteWindowFirstCutIndex n,
        nativeJetMass T κ ρ R R (d ⟨n,p⟩) (ν ⟨n,p⟩)) < ⊤ := by
      unfold nativeJetFamilyMass at hMass
      rwa [ENNReal.tsum_sigma'] at hMass
    have hr := (ENNReal.le_tsum r).trans_lt h
    unfold FiniteWindowFirstCutIndex at hr
    rw [ENNReal.tsum_sigma'] at hr
    exact (ENNReal.le_tsum i).trans_lt hr
  exact finiteWindowFirstPreparedRows_hasSum_of_logOrders w g J a j s q u hu κ ρ R hκ hρ hR
    τ hτ (E u) (hE u) (I := FiniteWindowFirstCutIndex) (fun p : I => (K p).degree)
    (fun p => (K p).degree_pos) (fun p => (K p).colors) d trim ν
    hMask hNeutral hVac hAn hBound hWeight hBranch hPostDirs hBatch hDirs hMass
    (fun r => finiteWindowGroupedFirstLogOrder_hasSum_of_incoming_and_vacuumPrefix w g j r κ ρ R hκ.le hρ hR
      U col q J a hVacPrefix s u hu hNeutral hMask₀ hV (hRows r) (hEach r))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
