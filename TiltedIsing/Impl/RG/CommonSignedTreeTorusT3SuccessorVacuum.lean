-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalPair
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected

/-! # Gaussian absorption and based logarithms on a common source ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Filter Grassmann Weak51
open scoped FirstSourceGaussianBanach Topology

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul
  uvJointTopologicalAdd uvJointBoundedSMul uvJointContinuousSMul

/-- The Gaussian ratio uses the remaining cutoff and deletes both
selected indices before any mode inverse is used. -/
theorem gaussianAt_of_caps (support : ℝ) (hsupport : 0 < support) :
    ∃ cap > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b)
        {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (j : ℕ) (V : JetKernel (movingNativeChart (P.O i y)).shell.p),
        let A := movingNativeChart (P.O i y)
        let h := (PhysicalT2BulkHistory.state A V (j+1)).1
        (∀ k, ‖(h k).2‖ ≤ 1/4) →
        ∀ (selected : Fin 2 → Fin G.modes), (physicalKernelGrid G A).IsPhysicalT2Nearest selected →
          GaussianAt G A V selected j := by
  obtain ⟨cap,hcap,hGaussian⟩ := physicalT2_gridGaussianAbsorption_of_caps support hsupport
  exact ⟨cap,hcap,hGaussian⟩

/-- Finite Gaussian contraction and field conversion preserve analytic
dependence on the source coordinates at any fixed depth. -/
theorem moment_analyticAt {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) {Z : CoefficientRgFiniteSource E → Algebra G.modes}
    {X : CoefficientRgFiniteSource E} (hZ : AnalyticAt ℂ Z X) (j : ℕ) :
    AnalyticAt ℂ (moment G A V Z j) X := by
  induction j with
  | zero => exact hZ
  | succ j ih =>
    let Y := moment G A V Z j
    let P₀ := ExteriorAlgebra.map (LinearMap.id.prod (G.projection (physicalNativeShellChart A) (j+1)))
    let P : Algebra G.modes →L[ℂ] GaussianExternalAlgebra G.modes G.modes :=
      P₀.toLinearMap.toContinuousLinearMap
    let L := firstSourceGaussianContinuous (d := G.modes)
      (physicalTorusGridMatrix G A j (PhysicalT2BulkHistory.state A V j).1)
    let S : Algebra G.modes →L[ℂ] Algebra G.modes :=
      (fieldMap G A V j).toLinearMap.toContinuousLinearMap
    let K := bilinearExp G.modes (kineticSubtraction G A V j)
    let Y₀ (x : CoefficientRgFiniteSource E) :=
      if j = 0 then Y x else (fieldMap G A V j) (Y x * K)
    have hY : AnalyticAt ℂ Y X := ih
    have h : AnalyticAt ℂ Y₀ X := by
      by_cases hj : j = 0
      · have he : Y₀ = Y := funext fun x => if_pos hj
        exact he.symm ▸ hY
      · have he : Y₀ = fun x => (fieldMap G A V j) (Y x * K) := funext fun x => if_neg hj
        rw [he]
        have hMul : AnalyticAt ℂ (fun x => Y x * K) X :=
          hY.fun_mul (analyticAt_const (v := K))
        have hS : AnalyticAt ℂ (fun y => (fieldMap G A V j) y) (Y X * K) := S.analyticAt _
        exact AnalyticAt.comp (f := fun x : CoefficientRgFiniteSource E => Y x * K) (x := X) hS hMul
    have hP : AnalyticAt ℂ (fun x => P (Y₀ x)) X := (P.analyticAt _).comp h
    exact (L.analyticAt _).comp hP

private theorem exists_basedLog_of_analyticOnNhd {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {r : ℝ} (hr : 0 < r)
    (f : X → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (h₀ : f 0 = 1) (hNe : ∀ x ∈ Metric.ball 0 r, f x ≠ 0) :
    ∃ L : X → ℂ, AnalyticOnNhd ℂ L (Metric.ball 0 r) ∧ L 0 = 0 ∧
      ∀ x ∈ Metric.ball 0 r, Complex.exp (L x) = f x := by
  let U : Set X := Metric.ball 0 r
  have hOpen : IsOpen U := Metric.isOpen_ball
  have hCenter : (0 : X) ∈ U := Metric.mem_ball_self hr
  letI basedLogContractible : ContractibleSpace U := Metric.contractibleSpace_ball hr
  have hSimple : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have hCont : ContinuousOn f U := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hImage : 0 ∉ f '' U := by
    rintro ⟨x,hx,h⟩
    exact hNe x hx h
  obtain ⟨L,hL,hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hSimple hOpen hCont hImage
  refine ⟨fun x => L x - L 0, ?_, sub_self _, ?_⟩
  · intro x hx
    have hcont : ContinuousAt L x := (hL x hx).continuousAt (hOpen.mem_nhds hx)
    have hIm : ContinuousAt (fun y => (L y - L x).im) x :=
      Complex.continuous_im.continuousAt.comp (hcont.sub continuousAt_const)
    have hlo : ∀ᶠ y in 𝓝 x, -Real.pi < (L y - L x).im :=
      continuousAt_const.eventually_lt hIm (by simpa using (neg_lt_zero.mpr Real.pi_pos))
    have hhi : ∀ᶠ y in 𝓝 x, (L y - L x).im < Real.pi :=
      hIm.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
    have hlocal : (fun y => Complex.log (f y / f x)) =ᶠ[𝓝 x] fun y => L y - L x := by
      filter_upwards [hOpen.mem_nhds hx,hlo,hhi] with y hy hlow hhigh
      rw [← hExp hy, ← hExp hx]
      change Complex.log (Complex.exp (L y) / Complex.exp (L x)) = _
      rw [← Complex.exp_sub, Complex.log_exp hlow hhigh.le]
    have hAna : AnalyticAt ℂ (fun y => Complex.log (f y / f x)) x :=
      ((hf x hx).div_const (c := f x)).clog (by simp [div_self (hNe x hx)])
    have hLx : AnalyticAt ℂ (fun y => L y - L x) x := hAna.congr hlocal
    exact (hLx.add (analyticAt_const (v := L x - L 0))).congr
      (Eventually.of_forall fun y => by dsimp; ring)
  · intro x hx
    rw [Complex.exp_sub]
    rw [show Complex.exp (L x) = f x from hExp hx,
      show Complex.exp (L 0) = f 0 from hExp hCenter, h₀, div_one]

/-- Once both physical vacua are nonzero on the supplied ball, the
increment has an analytic based logarithm on that very ball. -/
theorem basedLogAt_of_vacua {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    {r : ℝ} (hr : 0 < r) (j : ℕ)
    (hZ : ∀ X, AnalyticAt ℂ Z X)
    (hVac : ∀ X ∈ Metric.ball (0 : CoefficientRgFiniteSource E) r,
      grassmannScalarPart G.modes (moment G A V Z j X) ≠ 0 ∧
      grassmannScalarPart G.modes (moment G A V Z (j+1) X) ≠ 0) :
    BasedLogAt G A V Z r j := by
  let aug := grassmannScalarPart G.modes
  let u := augmentationRatio G A V Z j
  let f := fun X => u X / u 0
  have hu (X : CoefficientRgFiniteSource E) (hx : X ∈ Metric.ball 0 r) : u X ≠ 0 :=
    div_ne_zero (hVac X hx).2 (hVac X hx).1
  have hzero := hu 0 (Metric.mem_ball_self hr)
  have hA (k : ℕ) (X : CoefficientRgFiniteSource E) :
      AnalyticAt ℂ (fun Y => aug (moment G A V Z k Y)) X :=
    (aug.toContinuousLinearMap.analyticAt _).comp (moment_analyticAt G A V (hZ X) k)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun X hx =>
    ((hA (j+1) X).div (hA j X) (hVac X hx).1).div_const
  exact exists_basedLog_of_analyticOnNhd hr f hf (div_self hzero)
    (fun X hx => div_ne_zero (hu X hx) hzero)

/-- Activity-order mass of the scalar log of the actual prepared
torus interaction. Augmentation commutes with the surviving generator
projection, so this scalar series needs only the shell covariance. -/
@[expose] def ScalarConnectedMass {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E) : Prop :=
  let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
  let L := gaussianCovarianceFunctional C
  let W := preparedInteraction G A V Z k X
  Summable (fun d => ‖firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries L W) d‖)

/-- The full scalar connected series, including its value at the zero
source, exponentiates to the actual shell augmentation ratio. -/
theorem augmentationRatio_eq_exp_of_scalarConnectedMass {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E) (hEven : GrassmannEven (Z X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0)
    (hMass : ScalarConnectedMass G A V Z k X) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let L := gaussianCovarianceFunctional C
    let W := preparedInteraction G A V Z k X
    augmentationRatio G A V Z k X = Complex.exp
      (∑' d, firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries L W) d) := by
  let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
  let W := preparedInteraction G A V Z k X
  let L := gaussianCovarianceFunctional C
  let f := firstSourceExternalMomentSeries L W
  have hL : L 1 = 1 := by
    simpa using gaussianCovarianceFunctional_pairWord C (Fin.elim0 : Fin 0 → Fin G.modes) Fin.elim0
  have hf : PowerSeries.coeff 0 f = 1 := by
    simp [f, firstSourceExternalMomentSeries, hL]
  change Summable (fun d => ‖firstSourceOrdinaryLogCoefficient f d‖) at hMass
  have hResum := firstSourceOrdinary_exp_log_tsum_of_summable f hf hMass
  obtain ⟨hNil,hExp⟩ := preparedInteraction_exp G A V Z k X hEven hVac
  obtain ⟨d,hd⟩ := hNil
  have hSum : (∑' n, PowerSeries.coeff n f) = L (IsNilpotent.exp W) := by
    rw [tsum_eq_sum (s := Finset.range d) (fun n hn => ?_), IsNilpotent.exp_eq_sum hd, map_sum]
    · simp only [f, firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv, Rat.cast_natCast]
      exact (L.map_smul _ _).symm
    · have hdn : d ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
      have hPow : W^n = 0 := pow_eq_zero_of_le hdn hd
      simp only [f, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, hPow, map_zero, smul_zero]
  have hScalar := congrArg (grassmannScalarPart G.modes) hExp
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply,
    map_smul, smul_eq_mul] at hScalar
  change augmentationRatio G A V Z k X = Complex.exp (∑' d, firstSourceOrdinaryLogCoefficient f d)
  rw [Complex.exp_eq_exp_ℂ, hResum, hSum, hScalar]
  unfold augmentationRatio
  rw [div_eq_mul_inv, mul_comm]

/-- The outgoing augmentation is nonzero on the same source ball
once the full connected orders are summable there. -/
theorem vacuum_succ_of_scalarConnectedMass {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E) (hEven : GrassmannEven (Z X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0)
    (hMass : ScalarConnectedMass G A V Z k X) :
    grassmannScalarPart G.modes (moment G A V Z (k+1) X) ≠ 0 := by
  intro hZero
  have hExp := augmentationRatio_eq_exp_of_scalarConnectedMass G A V Z k X hEven hVac hMass
  rw [augmentationRatio, hZero, zero_div] at hExp
  exact Complex.exp_ne_zero _ hExp.symm

/-- Even a one-mode shell can cancel a scalar-one incoming
polynomial. This is an algebraic check of the need for a vacuum estimate. -/
theorem oneMode_nonzero_input_zero_shell_vacuum :
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Algebra 1 := 1 - bilinearForm 1 C
    grassmannScalarPart 1 Y = 1 ∧
      grassmannScalarPart 1 (finiteVolumeShellMoment C LinearMap.id LinearMap.id Y) = 0
    := by
  intro C Y
  constructor
  · rw [show Y = 1 - bilinearForm 1 C from rfl, map_sub, referenceUV_scalarPart_one,
      grassmannScalarPart_bilinearForm_eq_zero, sub_zero]
  · have hOne : gaussianCovarianceFunctional C (1 : Algebra 1) = 1 := by
      simpa using gaussianCovarianceFunctional_pairWord C (Fin.elim0 : Fin 0 → Fin 1) Fin.elim0
    have hPair : gaussianCovarianceFunctional C (bilinearForm 1 C) = 1 := by
      have h := gaussianCovarianceFunctional_pairWord C (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
      simpa [C, bilinearForm, gaussianColourWord, ExteriorAlgebra.ιMulti_apply, pair,
        psiB, psiW, blackVector, whiteVector, Matrix.det_fin_one, Fin.sum_univ_one] using h
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply,
      show Y = 1 - bilinearForm 1 C from rfl, map_sub, hOne, hPair, sub_self]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
