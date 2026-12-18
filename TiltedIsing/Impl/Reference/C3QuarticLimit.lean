-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import Mathlib.Analysis.Analytic.Basic
import TiltedIsing.Impl.Reference.C3QuarticBootstrap
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Holomorphic quartic limit of the C.3 restart

§5.7.1 [`sec:sharp-source-flow`]. The analytic passage uses a common
summable bound on the signed increments and the linear coefficient of
the actual absorbed quartic at every depth.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG
open GMT20Parameters TwoBlock

private theorem nativeRestart_zero (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (L : ℝ) : gmt20NativeUVRestart P χ c v 0 L = 0 := by
  unfold gmt20NativeUVRestart
  have hweight (N : ℤ) : gmt20NativeUVWeight P χ c v 0 L N = 1 := by
    simp only [gmt20NativeUVWeight, gmt20NativeUVVertex, zero_div, zero_smul, map_zero,
      expTrunc_zero, partialWick_one, map_one]
  simp only [hweight, logNormalized_one, map_zero, Finsupp.zero_apply,
    tendsto_const_nhds.limUnder_eq, zero_smul, Finset.sum_const_zero]

/-- At zero coupling the UV restart and all subsequent ordinary potentials vanish. -/
theorem gmt20NativePotential_zero (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (j : ℕ) :
    gmt20NativePotential P χ c v 0 j = fun _ => 0 := by
  induction j with
  | zero => exact funext (nativeRestart_zero P χ c v)
  | succ j ih =>
    funext L
    have hz : P.scalarRatio (limitLocalValues c (fun _ => 0)) = 0 := by
      rw [limitLocalValues_zero]
      change -(0 : ℂ) / (P.sqrtDisc : ℂ) = 0
      simp
    have hk : localQuadratic c L (fun _ => 0) (fun _ => (0, 0)) = 0 := localQuadratic_zero c L
    simp only [gmt20NativePotential, ih, hz, gmt20NativeShellInput, zero_mul, neg_zero, hk,
      sub_zero, map_zero, expTrunc_zero, partialWick_one, logNormalized_one]

/-- Complex extension of the actual normalized native quartic. -/
noncomputable def packet7C3ComplexQuartic (G : AdaptedInfraredCutoffData) (j : ℕ) (g : ℂ) : ℂ :=
  gmt20NativeQuartic (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) packet7Gaussian g j

/-- The real slice is the existing readout. -/
theorem packet7C3ComplexQuartic_real (G : AdaptedInfraredCutoffData) (j : ℕ) (g : ℝ) :
    packet7C3ComplexQuartic G j g = packet7C3Quartic G g j := rfl

/-- The actual native quartic vanishes at the free coupling at every depth. -/
theorem packet7C3ComplexQuartic_zero (G : AdaptedInfraredCutoffData) (j : ℕ) :
    packet7C3ComplexQuartic G j 0 = 0 := by
  simp only [packet7C3ComplexQuartic, gmt20NativeQuartic, gmt20NativePotential_zero,
    limitLocalValues_zero, zero_div]

/-- A uniform bound on the analytic increments gives a holomorphic
limit of the restarted quartics. Their common free and first-order
coefficients pass to the limit, which has an analytic inverse at zero. -/
theorem packet7C3QuarticLimit_of_summableIncrements
    (G : AdaptedInfraredCutoffData) {r : ℝ} (hr : 0 < r) (A : ℕ → ℝ)
    (hA : Summable A)
    (hAnalytic : ∀ j, AnalyticOnNhd ℂ (packet7C3ComplexQuartic G j) (ball 0 r))
    (hIncrement : ∀ j g, g ∈ ball 0 r →
      ‖packet7C3ComplexQuartic G (j + 1) g - packet7C3ComplexQuartic G j g‖ ≤ A j)
    (hLinear : ∀ j, HasDerivAt (packet7C3ComplexQuartic G j) 1 0) :
    ∃ F inv : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 r) ∧
      TendstoUniformlyOn (packet7C3ComplexQuartic G) F atTop (ball 0 r) ∧
      F 0 = 0 ∧ HasDerivAt F 1 0 ∧ AnalyticAt ℂ inv 0 ∧
      (∀ᶠ g in 𝓝 0, inv (F g) = g) ∧ (∀ᶠ ell in 𝓝 0, F (inv ell) = ell) := by
  let Q := packet7C3ComplexQuartic G
  let I (j : ℕ) (g : ℂ) := Q (j + 1) g - Q j g
  let F g := Q 0 g + ∑' j, I j g
  have hsum := tendstoUniformlyOn_tsum_nat (f := I) hA hIncrement
  have hU : TendstoUniformlyOn Q F atTop (ball (0 : ℂ) r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hsum ε hε] with n hn g hg
    have ht : (∑ j ∈ Finset.range n, I j g) = Q n g - Q 0 g :=
      Finset.sum_range_sub (fun j => Q j g) n
    have h : dist (∑ j ∈ Finset.range n, I j g) (∑' j, I j g) < ε := by
      rw [dist_comm]
      exact hn g hg
    rw [ht] at h
    change dist (Q 0 g + ∑' j, I j g) (Q n g) < ε
    rw [dist_comm]
    simpa only [dist_eq_norm, sub_add_eq_sub_sub] using h
  have hD : ∀ᶠ n in (atTop : Filter ℕ), DifferentiableOn ℂ (Q n) (ball 0 r) :=
    Eventually.of_forall fun j => (hAnalytic j).differentiableOn
  have hLoc := hU.tendstoLocallyUniformlyOn
  have hF := (hLoc.differentiableOn hD isOpen_ball).analyticOnNhd isOpen_ball
  have hzero : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hF0 : F 0 = 0 :=
    tendsto_nhds_unique (hLoc.tendsto_at hzero)
      (tendsto_const_nhds.congr fun j => (packet7C3ComplexQuartic_zero G j).symm)
  have hF' : deriv F 0 = 1 :=
    tendsto_nhds_unique ((hLoc.deriv hD isOpen_ball).tendsto_at hzero)
      (tendsto_const_nhds.congr fun j => (hLinear j).deriv.symm)
  have ha := hF 0 hzero
  have hderiv : HasDerivAt F 1 0 := by
    rw [← hF']
    exact ha.differentiableAt.hasDerivAt
  have hne : deriv F 0 ≠ 0 := hF'.trans_ne one_ne_zero
  let inv := ha.hasStrictDerivAt.localInverse F (deriv F 0) 0 hne
  refine ⟨F, inv, hF, hU, hF0, hderiv, ?_, ?_, ?_⟩
  · rw [← hF0]
    exact ha.analyticAt_localInverse hne
  · exact ha.hasStrictDerivAt.eventually_left_inverse hne
  · rw [← hF0]
    exact ha.hasStrictDerivAt.eventually_right_inverse hne

/-- The ordinary increment inequality gives summable control throughout
the common working disc, hence a holomorphic limit and a local inverse
when the uncontracted quartic gives the unit linear coefficient. -/
theorem packet7C3QuarticLimit_of_prefixIncrementInequality
    (G : AdaptedInfraredCutoffData) {a b A C ε r : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 0 < r)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * r ≤ ε)
    (hAnalytic : ∀ j, AnalyticOnNhd ℂ (packet7C3ComplexQuartic G j) (ball 0 r))
    (hLinear : ∀ j, HasDerivAt (packet7C3ComplexQuartic G j) 1 0)
    (hInitial : ∀ g ∈ ball (0 : ℂ) r, ‖packet7C3ComplexQuartic G 0 g‖ ≤ A * ‖g‖)
    (hStep : ∀ g ∈ ball (0 : ℂ) r, ∀ j, (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
      ‖packet7C3ComplexQuartic G (j + 1) g - packet7C3ComplexQuartic G j g‖ ≤
        C * (‖g‖ + ‖packet7C3ComplexQuartic G j g‖ ^ 2) * a ^ j +
        C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) *
          ‖packet7C3ComplexQuartic G (k + 1) g - packet7C3ComplexQuartic G k g‖) :
    ∃ F inv : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 r) ∧
      TendstoUniformlyOn (packet7C3ComplexQuartic G) F atTop (ball 0 r) ∧
      F 0 = 0 ∧ HasDerivAt F 1 0 ∧ AnalyticAt ℂ inv 0 ∧
      (∀ᶠ g in 𝓝 0, inv (F g) = g) ∧ (∀ᶠ ell in 𝓝 0, F (inv ell) = ell) := by
  let M := 2 * C * (1 + ε * A)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine packet7C3QuarticLimit_of_summableIncrements G hr (fun j => M * r * a ^ j)
    ((summable_geometric_of_lt_one ha.le ha').mul_left _) hAnalytic ?_ hLinear
  intro j g hg
  have hgr : ‖g‖ ≤ r := (mem_ball_zero_iff.mp hg).le
  have hworking : (A + M / (1 - a)) * ‖g‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hgr (by positivity)).trans hsmall
  have h := packet7C3_quarticBootstrap_of_prefixIncrementInequality (fun k => packet7C3ComplexQuartic G k g)
    ha ha' hb hba hA hC hε (norm_nonneg g) (hInitial g hg) hfeedback hworking (hStep g hg) j
  exact h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgr hM) (pow_nonneg ha.le _))

/-- The same conclusion when the increment estimate needs only the current quartic guard. -/
theorem packet7C3QuarticLimit_of_incrementInequality
    (G : AdaptedInfraredCutoffData) {a b A C ε r : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hr : 0 < r)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * r ≤ ε)
    (hAnalytic : ∀ j, AnalyticOnNhd ℂ (packet7C3ComplexQuartic G j) (ball 0 r))
    (hLinear : ∀ j, HasDerivAt (packet7C3ComplexQuartic G j) 1 0)
    (hInitial : ∀ g ∈ ball (0 : ℂ) r, ‖packet7C3ComplexQuartic G 0 g‖ ≤ A * ‖g‖)
    (hStep : ∀ g ∈ ball (0 : ℂ) r, ∀ j, ‖packet7C3ComplexQuartic G j g‖ ≤ ε →
      ‖packet7C3ComplexQuartic G (j + 1) g - packet7C3ComplexQuartic G j g‖ ≤
        C * (‖g‖ + ‖packet7C3ComplexQuartic G j g‖ ^ 2) * a ^ j +
        C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) *
          ‖packet7C3ComplexQuartic G (k + 1) g - packet7C3ComplexQuartic G k g‖) :
    ∃ F inv : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 r) ∧
      TendstoUniformlyOn (packet7C3ComplexQuartic G) F atTop (ball 0 r) ∧
      F 0 = 0 ∧ HasDerivAt F 1 0 ∧ AnalyticAt ℂ inv 0 ∧
      (∀ᶠ g in 𝓝 0, inv (F g) = g) ∧ (∀ᶠ ell in 𝓝 0, F (inv ell) = ell) :=
  packet7C3QuarticLimit_of_prefixIncrementInequality G ha ha' hb hba hA hC hε hr
    hfeedback hsmall hAnalytic hLinear hInitial (fun g hg j hj => hStep g hg j (hj j le_rfl))

end TiltedIsing.Impl.Reference
