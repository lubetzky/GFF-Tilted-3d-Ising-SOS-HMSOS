-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordPolarization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVScalarTaylor
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingAnalytic
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSeriesSum
import Mathlib.Tactic

/-! # Signed torus vacuum readouts at every positive source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology ENNReal NNReal

/-- Every positive derivative on a complex source line passes through the
normalized two-cutoff site series under its pointwise absolute disc bound. -/
theorem physicalTorusNativeVacuum_linePositive_eq_siteOrders_of_circleMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (m : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (hj : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (fast : Fin 2 → ℝ × ℝ → ℂ)
    (hC : ∀ j, physicalTorusUVEffectiveSiteCovariance G S O cut r out j =
      torusFirstTreesMovingSiteCovariance T G.twist (fast j))
    {R : ℝ≥0} (hR : 0 < R) (B : ℝ) :
    let c j k (t : ℂ) := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out (t • A) j k
    (∀ t : ℂ, ‖t‖ ≤ (R : ℝ) → ∀ j,
      Summable (fun k => ‖c j k t‖) ∧ (∑' k, ‖c j k t‖) ≤ B) →
    let Z (t : ℂ) := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E (t • A)
    let a := grassmannScalarPart G.modes
    let ratio (t : ℂ) := a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z t)) / a (Z t)
    let row k (t : ℂ) := c 1 k t - c 0 k t
    Summable (fun k => ‖iteratedDeriv (m+1) (row k) 0‖) ∧
      iteratedDeriv (m+1) (fun t => Complex.log (ratio t / ratio 0)) 0 =
        ∑' k, iteratedDeriv (m+1) (row k) 0 := by
  intro c hmass Z a ratio row
  let R' := R / 2
  have hR' : 0 < R' := div_pos hR (by norm_num)
  have hR'R : R' < R := by dsimp [R']; exact half_lt_self hR
  have hd (k : ℕ) : Differentiable ℂ (row k) := by
    apply Differentiable.sub
    · exact physicalTorusUVSiteLogOrder_directional_differentiable_of_fourier
        F β ξ hT G S O cut r out A 1 k (fast 1) (hC 1)
    · exact physicalTorusUVSiteLogOrder_directional_differentiable_of_fourier
        F β ξ hT G S O cut r out A 0 k (fast 0) (hC 0)
  have hc (t : ℂ) (ht : ‖t‖ ≤ (R : ℝ)) :
      Summable (fun k => ‖row k t‖) ∧ (∑' k, ‖row k t‖) ≤ B + B := by
    have h₀ := hmass t ht 0
    have h₁ := hmass t ht 1
    have hsum := h₁.1.add h₀.1
    have hle (k : ℕ) : ‖row k t‖ ≤ ‖c 1 k t‖ + ‖c 0 k t‖ := norm_sub_le _ _
    have hr := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine ⟨hr, (hr.tsum_le_tsum hle hsum).trans ?_⟩
    rw [h₁.1.tsum_add h₀.1]
    exact add_le_add h₁.2 h₀.2
  let p k := cauchyPowerSeries (row k) 0 R
  have hcircle (t : ℂ) (ht : t ∈ Metric.sphere (0 : ℂ) R) :=
    hc t (le_of_eq (by simpa [Metric.mem_sphere, dist_zero_right] using ht))
  obtain ⟨hTaylor, hp⟩ := scalarTaylorMass_summable_of_circleMass row hR' hR'R hd (B+B) hcircle
  have hR'real : 0 < (R' : ℝ) := hR'
  have hp' (k : ℕ) : HasFPowerSeriesOnBall (row k) (p k) 0 (ENNReal.ofReal (R' : ℝ)) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hp k
  let L (t : ℂ) := ∑' k, row k t
  obtain ⟨_, _, hL⟩ := hmsosSampledShell_tsum_hasPowerSeriesOnBall row hR'real p hp' hTaylor
  have hdiff := hmsosSampledShell_iteratedFDeriv_tsum_of_taylorMass row hR'real p hp' hTaylor
    (fun _ : Fin (m+1) => (1 : ℂ))
  simp_rw [← iteratedDeriv_eq_iteratedFDeriv] at hdiff
  refine ⟨hdiff.1, ?_⟩
  let det j := ∏ i, physicalTorusUVJetFactor G S O j i
  have hdet j : det j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hj j i)
  have hrval (t : ℂ) (ht : ‖t‖ ≤ (R : ℝ)) : ratio t = (det 1 / det 0) * Complex.exp (L t) :=
    (physicalTorusNativeVacuumRatio_eq_siteOrderDifference_of_summable F β ξ hT G S O cut r out v
      (t • A) hj (fun j => (hmass t ht j).1)).2
  have hzero : ‖(0 : ℂ)‖ ≤ (R : ℝ) := by simp
  have hratio : (fun t => ratio t / ratio 0) =ᶠ[𝓝 0] fun t => Complex.exp (L t - L 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < (R : ℝ) from hR)] with t ht
    have ht' : ‖t‖ ≤ (R : ℝ) := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    rw [hrval t ht', hrval 0 hzero, Complex.exp_sub, mul_div_mul_left _ _ (div_ne_zero (hdet 1) (hdet 0))]
  have hbranch : (fun t => Complex.log (ratio t / ratio 0)) =ᶠ[𝓝 0] fun t => L t - L 0 := by
    have hcont : ContinuousAt L 0 := hL.analyticAt.continuousAt
    obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.mp hcont Real.pi Real.pi_pos
    filter_upwards [hratio, Metric.ball_mem_nhds (0 : ℂ) hε] with t ht ht'
    have hi := (Complex.abs_im_le_norm (L t - L 0)).trans_lt (by
      rw [← dist_eq_norm]
      exact hb ht')
    rw [ht]
    exact Complex.log_exp (abs_lt.mp hi).1 (abs_lt.mp hi).2.le
  have heq := (hbranch.iteratedDeriv (m+1)).eq_of_nhds
  rw [heq, iteratedDeriv_fun_sub hL.analyticAt.contDiffAt contDiffAt_const,
    iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m), sub_zero]
  exact hdiff.2

/-- Apply the signed site expansion to a full ordered word, preserving
every source label through the finite polarization. -/
theorem physicalTorusNativeVacuum_allWord_hasSum_siteOrders_of_discMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge} (m : ℕ) (w : Fin (m+1) → E)
    (hj : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (fast : Fin 2 → ℝ × ℝ → ℂ)
    (hC : ∀ j, physicalTorusUVEffectiveSiteCovariance G S O cut r out j =
      torusFirstTreesMovingSiteCovariance T G.twist (fast j))
    {R : ℝ≥0} (hR : 0 < R) (B : ℝ) :
    let c j k (A : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out A j k
    (∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ (R : ℝ) → ∀ j,
      Summable (fun k => ‖c j k A‖) ∧ (∑' k, ‖c j k A‖) ≤ B) →
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E
    let a := grassmannScalarPart G.modes
    let ratio A := a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z A)) / a (Z A)
    let row k A := c 1 k A - c 0 k A
    HasSum (fun k => coefficientRgSourceTaylorReadout (row (k+1)) w)
      (coefficientRgSourceTaylorReadout (fun A => Complex.log (ratio A / ratio 0)) w) := by
  intro c hmass Z a ratio row
  have atZero (j : Fin 2) : Summable (fun k => ‖c j k 0‖) := (hmass 0 (by simp) j).1
  have hUV := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G S O cut r out v
    (0 : CoefficientRgFiniteSource E) 0 (hj 0) (atZero 0)
  have hShell := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G S O cut r out v
    (0 : CoefficientRgFiniteSource E) 1 (hj 1) (atZero 1)
  simp only [ite_true] at hUV
  simp only [one_ne_zero, ite_false] at hShell
  have hNZ₀ : a (Z 0) ≠ 0 := by
    rw [show a (Z 0) = _ from hUV]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hj 0 i)) (Complex.exp_ne_zero _)
  have hNZ₁ : a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z 0)) ≠ 0 := by
    rw [show a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z 0)) = _ from hShell]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hj 1 i)) (Complex.exp_ne_zero _)
  have hLog : AnalyticAt ℂ (fun A => Complex.log (ratio A / ratio 0)) 0 :=
    (physicalTorusRegularReadouts_of_vacua G (movingNativeChart O) v Z
      (physicalTorusCompensatedUVPolynomial_analyticAt F β ξ hT G S O cut r out E 0) hNZ₀ hNZ₁).2.2
  have hRow (k : ℕ) : AnalyticAt ℂ (row k) 0 := by
    suffices hf : ∀ j : Fin 2, AnalyticAt ℂ (fun A => c j k A) 0 by
      exact (hf 1).sub (hf 0)
    intro j
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    have hterm (A : CoefficientRgFiniteSource E) : c j k A =
        ∑ p : Fin k → TorusFirstTreesInput T J,
          torusFirstTreesMovingSiteTupleCoefficient cut.cutoff.weights G.twist (fast j) (fun _ => 0)
            0 0 (d := 0) Fin.elim0 p (fun z => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern z) *
              torusFirstTreesMovingInputActivity F β ξ hT z) (torusFirstStepProjectSources T E A) ∅ /
                (k.factorial : ℂ) := by
      unfold c physicalTorusUVSiteLogOrder
      rw [hC j]
      exact physicalTorusUVBareSiteOrder_eq_movingTupleSum F β ξ hT cut G.twist J
        (torusFirstStepProjectSources T E A) (fast j) (fun _ => 0) 0 0 k
    simp_rw [hterm]
    apply Finset.analyticAt_fun_sum
    intro p _
    simp only [torusFirstTrees_movingSiteTupleCoefficient_eq_sourceProduct]
    have hproj (q : RGTorusEdgeOrbit T) : AnalyticAt ℂ
        (fun A : CoefficientRgFiniteSource E => torusFirstStepProjectSources T E A q) 0 := by
      unfold torusFirstStepProjectSources
      apply Finset.analyticAt_fun_sum
      intro i _
      split_ifs
      · let f : CoefficientRgFiniteSource E →ₗ[ℂ] ℂ := LinearMap.proj i
        exact f.toContinuousLinearMap.analyticAt 0
      · exact analyticAt_const
    have hfactor (i : Fin k) : AnalyticAt ℂ
        (fun A : CoefficientRgFiniteSource E => torusFirstTreesInputSourceFactor
          (torusFirstStepProjectSources T E A) (p i)) 0 := by
      cases p i with
      | inl P =>
        exact P.val.analyticAt_fun_prod (fun q _ => (hproj q).cexp')
      | inr q => exact (hproj q.val).cexp'.sub analyticAt_const
    exact ((Finset.univ.analyticAt_fun_prod (fun i _ => hfactor i)).fun_mul analyticAt_const).div_const
  let D (S : Finset (Fin (m+1))) : CoefficientRgFiniteSource E :=
    ∑ j ∈ Finset.univ \ S, Pi.single (w j) 1
  let R' : ℝ≥0 := R / ((m : ℝ≥0)+2)
  have hR' : 0 < R' := div_pos hR (by positivity)
  let log := fun A => Complex.log (ratio A / ratio 0)
  let diag (f : CoefficientRgFiniteSource E → ℂ) (u : CoefficientRgFiniteSource E) :=
    iteratedDeriv (m+1) (fun t : ℂ => f (t • u)) 0
  have hBound (J : Finset (Fin (m+1))) : ‖D J‖ ≤ (m : ℝ)+2 := by
    have hFin : (Finset.univ \ J).card ≤ m+1 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ J)
    have hc : (((Finset.univ \ J).card : ℕ) : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast hFin
    calc
      _ ≤ ∑ j ∈ Finset.univ \ J, ‖(Pi.single (w j) 1 : CoefficientRgFiniteSource E)‖ :=
        norm_sum_le _ _
      _ = ((Finset.univ \ J).card : ℝ) := by simp [Pi.norm_single,nsmul_eq_mul]
      _ ≤ _ := hc.trans (by linarith)
  have hLine (J : Finset (Fin (m+1))) :
      HasSum (fun k => diag (row k) (D J)) (diag log (D J)) := by
    have hM (t : ℂ) (ht : ‖t‖ ≤ (R' : ℝ)) : ‖t • D J‖ ≤ (R : ℝ) := by
      rw [norm_smul]
      refine (mul_le_mul ht (hBound J) (norm_nonneg _) R'.coe_nonneg).trans_eq ?_
      dsimp [R']
      push_cast
      exact div_mul_cancel₀ _ (by positivity)
    have h := physicalTorusNativeVacuum_linePositive_eq_siteOrders_of_circleMass F β ξ hT G S O cut r out
      v m (D J) hj fast hC hR' B (fun t ht j => hmass _ (hM t ht) j)
    have hEq : diag log (D J) = ∑' k, diag (row k) (D J) := by
      simpa only [diag,log,zero_smul] using h.2
    exact (h.1.of_norm.hasSum_iff).mpr hEq.symm
  have h := hasSum_sum (s := (Finset.univ : Finset (Fin (m+1))).powerset)
    (fun S _ => (hLine S).mul_left ((-1 : ℂ)^S.card))
  have h' := h.mul_left ((((m+1).factorial : ℂ)⁻¹)^2)
  have hSum : HasSum (fun k => coefficientRgSourceTaylorReadout (row k) w)
      (coefficientRgSourceTaylorReadout log w) := by
    rw [allWord_sourceTaylor_polarization log hLog (m+1) w]
    exact h'.congr_fun (fun k => allWord_sourceTaylor_polarization (row k) (hRow k) (m+1) w)
  have hZero : coefficientRgSourceTaylorReadout (row 0) w = 0 := by
    have he : row 0 = fun _ => 0 := by
      funext t
      simp [row,c,physicalTorusUVSiteLogOrder,firstSourceOrdinaryLogCoefficient]
    rw [he]
    unfold coefficientRgSourceTaylorReadout
    simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  rw [← hasSum_nat_add_iff' 1] at hSum
  simpa only [Finset.range_one,Finset.sum_singleton,hZero,sub_zero] using hSum

end TiltedIsing.Impl.RG.Packet3

