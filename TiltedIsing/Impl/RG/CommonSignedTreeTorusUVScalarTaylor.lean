-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusScalarTaylorMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumOrders
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingAnalytic
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSeriesSum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Repeated-source differentiation of the native scalar increment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology ENNReal NNReal

private theorem projectSources_smul {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (z : ℂ) (A : CoefficientRgFiniteSource E) (e : RGTorusEdgeOrbit T) :
    torusFirstStepProjectSources T E (z • A) e = z * torusFirstStepProjectSources T E A e := by
  unfold torusFirstStepProjectSources
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

/-- Each order of the actual native site logarithm is entire in a
source direction. The original labelled pattern factors, including
free edge increments, give the entire dependence. -/
theorem physicalTorusUVSiteLogOrder_directional_differentiable_of_fourier
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) (j : Fin 2) (k : ℕ)
    (fast : ℝ × ℝ → ℂ)
    (hC : physicalTorusUVEffectiveSiteCovariance G S O cut r out j =
      torusFirstTreesMovingSiteCovariance T G.twist fast) :
    Differentiable ℂ (fun t : ℂ => physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out (t • A) j k) := by
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let a := torusFirstStepProjectSources T E A
  let base (p : TorusFirstTreesInput T J) := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
    torusFirstTreesMovingInputActivity F β ξ hT p
  have hterm (t : ℂ) : physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out (t • A) j k =
      ∑ p : Fin k → TorusFirstTreesInput T J,
        torusFirstTreesMovingSiteTupleCoefficient cut.cutoff.weights G.twist fast (fun _ => 0) 0 0
          (d := 0) Fin.elim0 p base (fun e => t * a e) ∅ / (k.factorial : ℂ) := by
    unfold physicalTorusUVSiteLogOrder
    rw [hC, show torusFirstStepProjectSources T E (t • A) = fun e => t * a e from
      funext (projectSources_smul t A)]
    exact physicalTorusUVBareSiteOrder_eq_movingTupleSum F β ξ hT cut G.twist J
      (fun e => t * a e) fast (fun _ => 0) 0 0 k
  simp_rw [hterm]
  apply Differentiable.fun_sum
  intro p _
  simp only [torusFirstTrees_movingSiteTupleCoefficient_eq_sourceProduct]
  have hfac (i : Fin k) :
      Differentiable ℂ (fun t : ℂ => torusFirstTreesInputSourceFactor (fun e => t * a e) (p i)) :=
    torusFirstTreesInputSourceFactor_directional_differentiable a (p i)
  fun_prop

/-- On a repeated source line, sum both native site series before taking
 the incremental logarithm. A pointwise absolute mass bound for each
 cutoff on the source disc suffices for absolute order-two summation
 and passage of the second derivative through the signed series. -/
theorem physicalTorusNativeVacuum_lineSecond_eq_siteOrders_of_circleMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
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
    Summable (fun k => ‖iteratedDeriv 2 (row k) 0‖) ∧
      iteratedDeriv 2 (fun t => Complex.log (ratio t / ratio 0)) 0 =
        ∑' k, iteratedDeriv 2 (row k) 0 := by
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
    (fun _ : Fin 2 => (1 : ℂ))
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
  have heq := (hbranch.iteratedDeriv 2).eq_of_nhds
  rw [heq, iteratedDeriv_fun_sub hL.analyticAt.contDiffAt contDiffAt_const,
    iteratedDeriv_const, ite_eq_right (by decide : (2 : ℕ) ≠ 0), sub_zero]
  exact hdiff.2

private theorem analyticIteratedDeriv_sourceLine {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {f : X → ℂ} (hf : AnalyticAt ℂ f 0) (u : X) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => f (z • u)) 0 = iteratedFDeriv ℂ k f 0 (fun _ => u) := by
  let L : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  obtain ⟨p, hp⟩ := hf
  have hp' : HasFPowerSeriesAt f p (L 0) := by rwa [map_zero]
  obtain ⟨s, hs⟩ := hp'.compContinuousLinearMap (u := L)
  obtain ⟨r, hr⟩ := hp
  rw [show (fun z : ℂ => f (z • u)) = f ∘ L from rfl, iteratedDeriv_eq_iteratedFDeriv,
    ← hs.factorial_smul 1 k, ← hr.factorial_smul u k]
  change k.factorial • (p.compContinuousLinearMap L k (fun _ => 1)) =
    k.factorial • (p k (fun _ => u))
  simp [FormalMultilinearSeries.compContinuousLinearMap, L]

/-- The ordered repeated-edge Taylor coefficient of the physical
 incremental log vacuum is the absolutely summed coefficient of the
 corresponding signed site orders. The connected orders still count
 labelled UV insertion vertices on the original patch sites. -/
theorem physicalTorusNativeVacuum_repeated_eq_siteOrders_of_circleMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge} (e : E)
    (hj : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (fast : Fin 2 → ℝ × ℝ → ℂ)
    (hC : ∀ j, physicalTorusUVEffectiveSiteCovariance G S O cut r out j =
      torusFirstTreesMovingSiteCovariance T G.twist (fast j))
    {R : ℝ≥0} (hR : 0 < R) (B : ℝ) :
    let c j k (A : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out A j k
    let u : CoefficientRgFiniteSource E := Pi.single e 1
    (∀ t : ℂ, ‖t‖ ≤ (R : ℝ) → ∀ j,
      Summable (fun k => ‖c j k (t • u)‖) ∧ (∑' k, ‖c j k (t • u)‖) ≤ B) →
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E
    let a := grassmannScalarPart G.modes
    let ratio A := a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z A)) / a (Z A)
    let row k A := c 1 k A - c 0 k A
    let e₂ : Fin 2 → E := fun _ => e
    Summable (fun k => ‖coefficientRgSourceTaylorReadout (row k) e₂‖) ∧
      coefficientRgSourceTaylorReadout (fun A => Complex.log (ratio A / ratio 0)) e₂ =
        ∑' k, coefficientRgSourceTaylorReadout (row k) e₂ := by
  intro c u hmass Z a ratio row e₂
  have h := physicalTorusNativeVacuum_lineSecond_eq_siteOrders_of_circleMass F β ξ hT G S O cut r out
    v u hj fast hC hR B hmass
  have atZero (j : Fin 2) : Summable (fun k => ‖c j k 0‖) := by
    simpa only [zero_smul] using (hmass 0 (by simp) j).1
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
  have hrowRead (k : ℕ) : coefficientRgSourceTaylorReadout (row k) e₂ =
      ((Nat.factorial 2 : ℂ)⁻¹) * iteratedDeriv 2 (fun t : ℂ => row k (t • u)) 0 := by
    rw [analyticIteratedDeriv_sourceLine (hRow k)]
    rfl
  have hlogRead : coefficientRgSourceTaylorReadout (fun A => Complex.log (ratio A / ratio 0)) e₂ =
      ((Nat.factorial 2 : ℂ)⁻¹) * iteratedDeriv 2 (fun t : ℂ => Complex.log (ratio (t • u) / ratio 0)) 0 := by
    rw [analyticIteratedDeriv_sourceLine hLog]
    rfl
  have hder := h.2
  change iteratedDeriv 2 (fun t : ℂ => Complex.log (ratio (t • u) / ratio (0 • u))) 0 = _ at hder
  rw [zero_smul] at hder
  simp only [hrowRead, hlogRead, norm_mul, tsum_mul_left]
  exact ⟨h.1.mul_left _, congrArg (((Nat.factorial 2 : ℂ)⁻¹) * ·) hder⟩

end TiltedIsing.Impl.RG.Packet3

