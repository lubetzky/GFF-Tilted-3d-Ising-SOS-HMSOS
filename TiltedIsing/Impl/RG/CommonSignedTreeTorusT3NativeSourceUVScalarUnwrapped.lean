-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVRows
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVOrderSum
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVScalarTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusScalarTaylorMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSeriesSum
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The logarithm branch on the uniform native UV disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped NNReal ENNReal Topology FirstSourceGaussianBanach

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

private theorem centeredScalarLine_hasPowerSeries_of_discMass
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (order : ℕ → X → ℂ) (hOrder : ∀ k x, AnalyticAt ℂ (order k) x)
    {r M : ℝ} (x : X) (hx : ‖x‖ ≤ r)
    (hMass : ∀ y, ‖y‖ ≤ 4 * r → Summable (fun k => ‖order k y‖) ∧
      (∑' k, ‖order k y‖) ≤ M) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesOnBall (fun z : ℂ => ∑' k, (order k (z • x) - order k 0)) p 0
      (2 : ℝ≥0∞) := by
  let row k (z : ℂ) := order k (z • x) - order k 0
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  have h0 := hMass 0 (by rw [norm_zero]; exact mul_nonneg (by norm_num) hr)
  have hDiff (k : ℕ) : Differentiable ℂ (row k) := fun z =>
    (((hOrder k (z • x)).differentiableAt.comp z (differentiable_id.smul_const x z)).sub_const _)
  have hCircle (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) (4 : ℝ≥0)) :
      Summable (fun k => ‖row k z‖) ∧ (∑' k, ‖row k z‖) ≤ (M + M) := by
    have hz' : ‖z‖ = (4 : ℝ) := by simpa only [Metric.mem_sphere, dist_zero_right, NNReal.coe_ofNat] using hz
    have hzMass := hMass (z • x) (by rw [norm_smul, hz']; gcongr)
    have hle k : ‖row k z‖ ≤ ‖order k (z • x)‖ + ‖order k 0‖ := norm_sub_le _ _
    have hs := (hzMass.1.add h0.1).of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine ⟨hs, (hs.tsum_le_tsum hle (hzMass.1.add h0.1)).trans ?_⟩
    exact (hzMass.1.tsum_add h0.1).le.trans (add_le_add hzMass.2 h0.2)
  obtain ⟨hm, hp⟩ := scalarTaylorMass_summable_of_circleMass row
    (show (0 : ℝ≥0) < 2 by norm_num) (show (2 : ℝ≥0) < 4 by norm_num) hDiff (M + M) hCircle
  have h := (hmsosSampledShell_tsum_hasPowerSeriesOnBall row
    (show (0 : ℝ) < 2 by norm_num) (fun k => cauchyPowerSeries (row k) 0 (4 : ℝ≥0))
    (fun k => by simpa using hp k) (by simpa using hm)).2.2
  exact ⟨_, by simpa [row] using h⟩

/-- On each complex line the centered native UV order sum is analytic
without a choice of logarithm branch. The positive-order winding bound
then controls that sum, so a uniform bound on the bulk UV term fixes the
principal branch throughout the source disc (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
noncomputable def physicalT3_nativeUVScalarTaylorRows_of_discMass_and_orderBounds
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (ρ : ℝ) {E : Finset CoefficientRgEdge}
    (fast : ℝ × ℝ → ℂ)
    (hC : physicalTorusUVEffectiveSiteCovariance G S O cut ρ G.sites 0 =
      torusFirstTreesMovingSiteCovariance T G.twist fast)
    (bulkUV : CoefficientRgFiniteSource E → ℂ) {r K factor M : ℝ}
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hfactor : 0 ≤ factor) (hSmall : (E.card : ℝ) * K * r ≤ 1 / 2)
    (hzero : bulkUV 0 = 0) (hbulk : ∀ X, ‖X‖ ≤ 2 * r → AnalyticAt ℂ bulkUV X)
    (hbulkNorm : ∀ X, ‖X‖ ≤ r → factor + ‖bulkUV X‖ < Real.pi)
    (hJet : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut ρ G.sites E
    let aug X := grassmannScalarPart G.modes (Z X)
    let order (X : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut ρ G.sites X 0
    let defect X := Complex.log (aug X / aug 0) - bulkUV X
    (∀ X, ‖X‖ ≤ 4 * r → Summable (fun k => ‖order X k‖) ∧ (∑' k, ‖order X k‖) ≤ M) →
    (∀ m (e : Fin (m+1) → E), ‖coefficientRgSourceTaylorReadout defect e‖ ≤ K^(m+1) * factor) →
    HmsosSampledScalarTaylorRows E r K factor defect := by
  intro Z aug order defect hMass hBound
  let center (X : CoefficientRgFiniteSource E) := ∑' k, (order X k - order 0 k)
  have hrad : ‖(0 : CoefficientRgFiniteSource E)‖ ≤ 4 * r := by rw [norm_zero]; positivity
  have hRead X (hX : ‖X‖ ≤ 4 * r) (hCenter : ‖center X‖ < Real.pi) :=
    physicalT3_nativeUVSourceScalar_of_summableOrders F β ξ hT G S O cut ρ X hJet
      (hMass 0 hrad).1 (hMass X hX).1 hCenter
  have hc₀ : center 0 = 0 := by simp [center]
  have hAug0 : aug 0 ≠ 0 := (hRead 0 hrad (by rw [hc₀, norm_zero]; exact Real.pi_pos)).1
  have hf₀ : defect 0 = 0 := by simp [defect, hAug0, hzero]
  have ha : AnalyticAt ℂ aug 0 :=
    ((grassmannScalarPart G.modes).toContinuousLinearMap.analyticAt _).comp
      (physicalTorusCompensatedUVPolynomial_analyticAt F β ξ hT G S O cut ρ G.sites E 0)
  have hf : AnalyticAt ℂ defect 0 := ((ha.div_const (c := aug 0)).clog
    (by simpa only [div_self hAug0] using Complex.one_mem_slitPlane)).sub
      (hbulk 0 (by rw [norm_zero]; positivity))
  have hOrder k X : AnalyticAt ℂ (order · k) X :=
    siteOrder_analyticAt_of_fourier F β ξ hT G S O cut ρ 0 k fast hC X
  let rows : HmsosSampledScalarTaylorRows E r K factor (fun X => center X - bulkUV X) := by
    refine ⟨fun _ e => coefficientRgSourceTaylorReadout defect e, hBound, ?_⟩
    intro X hX
    let G₁ (z : ℂ) := center (z • X)
    let G₂ (z : ℂ) := bulkUV (z • X)
    obtain ⟨p, hp⟩ := centeredScalarLine_hasPowerSeries_of_discMass (fun k X => order X k) hOrder X hX hMass
    have hG₁ : HasFPowerSeriesOnBall G₁ p 0 (2 : ℝ≥0∞) := hp
    have hG₂ : DifferentiableOn ℂ G₂ (Metric.closedBall 0 (2 : ℝ)) := by
      intro z hz
      have hz' : ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      have hzx : ‖z • X‖ ≤ 2 * r := by rw [norm_smul]; gcongr
      exact ((hbulk _ hzx).differentiableAt.comp z (differentiable_id.smul_const X z)).differentiableWithinAt
    have hSeries := hG₁.sub (hG₂.hasFPowerSeriesOnBall (R := (2 : ℝ≥0)) (by norm_num))
    have hLocal : (fun z : ℂ => defect (z • X)) =ᶠ[𝓝 0] fun z => G₁ z - G₂ z := by
      have hCont : ContinuousAt G₁ 0 := hG₁.analyticAt.continuousAt
      have hSmallLocal : ∀ᶠ z in 𝓝 (0 : ℂ), ‖G₁ z‖ < Real.pi :=
        hCont.norm.eventually_lt continuousAt_const (by simpa [G₁, hc₀] using Real.pi_pos)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 2), hSmallLocal] with z hz hSmallZ
      have hz' : ‖z‖ ≤ 2 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
      have hzx : ‖z • X‖ ≤ 4 * r := by
        rw [norm_smul]
        exact (mul_le_mul hz' hX (norm_nonneg _) (by norm_num)).trans (by linarith)
      exact congrArg (· - bulkUV (z • X)) (hRead _ hzx hSmallZ).2.2
    have hsum := hSeries.hasSum_iteratedFDeriv (y := (1 : ℂ)) (by simp [Metric.mem_eball, edist_dist])
    have hline (m : ℕ) : iteratedFDeriv ℂ m (G₁ - G₂) 0 (fun _ => (1 : ℂ)) =
        iteratedFDeriv ℂ m defect 0 (fun _ => X) := by
      change (fun z : ℂ => defect (z • X)) =ᶠ[𝓝 0] G₁ - G₂ at hLocal
      rw [← (hLocal.iteratedFDeriv ℂ m).eq_of_nhds, ← iteratedDeriv_eq_iteratedFDeriv]
      exact analyticIteratedDeriv_sourceLine hf X m
    simp_rw [hline, smul_eq_mul, ← coefficientRgSourceTaylorSum_eq_diagonalDerivative] at hsum
    have hval : (G₁ - G₂) (0 + 1) = center X - bulkUV X := by simp [G₁, G₂]
    rw [hval] at hsum
    have h0 : coefficientRgSourceTaylorSum 0 (coefficientRgSourceTaylorReadout defect) X = 0 := by
      rw [coefficientRgSourceTaylorSum_eq_diagonalDerivative]
      simp [hf₀]
    exact (by
      have hs := (hasSum_nat_add_iff' 1).2 hsum
      rw [Finset.range_one, Finset.sum_singleton, h0, sub_zero] at hs
      exact hs :
      HasSum (fun m => hmsosSampledScalarOrder m (coefficientRgSourceTaylorReadout defect) X)
        (center X - bulkUV X)).tsum_eq.symm
  refine ⟨rows.coefficient, rows.bound, ?_⟩
  intro X hX
  have hDefectNorm := sampledScalarTaylor_norm_le rows hr hK hfactor hSmall X hX
  have hCenter : ‖center X‖ < Real.pi := by
    have h := norm_sub_le (center X - bulkUV X) (-bulkUV X)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
    exact (h.trans (add_le_add hDefectNorm le_rfl)).trans_lt (hbulkNorm X hX)
  have hX' : ‖X‖ ≤ 4 * r := hX.trans (by linarith)
  have h := (hRead X hX' hCenter).2.2
  exact (congrArg (· - bulkUV X) h).trans (rows.expansion X hX)

end TiltedIsing.Impl.RG.Packet3
