-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualGrid
import TiltedIsing.Impl.Transfer.LastModeMovingShellHistory
import TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import Mathlib.Tactic

/-! # Regularity of the stopped quadratic logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter Set Lozenge Dimers Topology MeasureTheory
open scoped ContDiff Topology

private theorem lastMode_planarResidual_eq_zero_of_cutoff
    (D : AdaptedInfraredCutoffData) (Z z : ℝ) (j : ℕ) (ν : Fin 2) (q : ℝ × ℝ)
    (hq : adaptedInfraredCutoff D j q = 0) :
    lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q = 0 := by
  by_cases hz : q = 0 <;> simp [lastModeGridQuadraticLog, lastModeGridSmoothLog, hz, hq]

private theorem lastMode_planarResidual_continuousAt_zero
    (D : AdaptedInfraredCutoffData) {Z z : ℝ} (hZ : 0 < Z) (hz : |z| ≤ 1 / 4)
    (j : ℕ) (ν : Fin 2) :
    ContinuousAt (fun q => lastModeGridQuadraticLog D Z z j ν q -
      lastModeGridSmoothLog D z j q) 0 := by
  obtain ⟨a, B, ha, hB, hbound⟩ := lastModeGridQuadraticLog_sub_smooth_le D
  let f := fun q => lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q
  have hf : f 0 = 0 := by simp [f, lastModeGridQuadraticLog]
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [hf, tendsto_zero_iff_norm_tendsto_zero]
  have hm : Tendsto momentumNorm (𝓝 (0 : ℝ × ℝ)) (𝓝 0) := by
    apply squeeze_zero' (g := fun q => Real.sqrt 2 * ‖q‖)
    · exact Eventually.of_forall momentumNorm_nonneg
    · exact Eventually.of_forall momentumNorm_le_sqrt_two_mul_productNorm
    · have h := ((continuous_norm.continuousAt (x := (0 : ℝ × ℝ))).const_mul (Real.sqrt 2)).tendsto
      simpa only [norm_zero, mul_zero] using h
  apply squeeze_zero' (g := fun q => B * |z| * Z⁻¹ * momentumNorm q)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · have hchart := hm.eventually_lt_const (mul_pos (by norm_num : (0 : ℝ) < 4) D.shell.dStar.property)
    have hsmall := hm.eventually_lt_const (mul_pos ha hZ)
    filter_upwards [hchart, hsmall] with q hq hq'
    exact hbound Z z j ν q hZ hz hq.le hq'.le
  · simpa using hm.const_mul (B * |z| * Z⁻¹)

private theorem lastMode_planarResidual_regular_of_denominator
    (D : AdaptedInfraredCutoffData) {Z z c : ℝ} (hZ : 0 < Z)
    (hz : |z| ≤ 1 / 4) (hc : 0 < c) (j : ℕ) (ν : Fin 2)
    (hzsmall : 4 * |z| * ‖D.shell.differential ν‖ ≤ c)
    (hden : ∀ q : ℝ × ℝ, q ≠ 0 → adaptedInfraredCutoff D j q ≠ 0 →
      c * Z * momentumNorm q ≤ ‖(Z : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖)
    {A : ℝ} (hA : 0 < A)
    (hTaylor : ∀ q, ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
      A * momentumNorm q ^ 2)
    {x : ℝ × ℝ} (hx : x ≠ 0) :
    let f := fun q => lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q
    ContDiffAt ℝ ∞ f x ∧ ‖f x‖ ≤ 2 * (A / c) * |z| * Z⁻¹ * momentumNorm x := by
  let f := fun q => lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q
  let χ := adaptedInfraredCutoff D j
  by_cases hs : x ∈ closure (Function.support χ)
  · let L := linearDispersion D.shell ν
    let R := fun q => localDispersion D.shell ν q - L q
    let G := fun q => (Z : ℂ) * L q + R q
    let U := fun q => (z : ℂ) * (χ q : ℂ)
    have hL : ContDiff ℝ ∞ L := (D.shell.differential ν).contDiff
    have hR : ContDiff ℝ ∞ R :=
      (D.shell.D_gevreyTwo.1.comp (by fun_prop : ContDiff ℝ ∞
        (fun q : ℝ × ℝ => D.shell.p ν + q))).sub hL
    have hG : ContDiff ℝ ∞ G := (contDiff_const.mul hL).add hR
    have hχ : ContDiff ℝ ∞ χ :=
      D.shell.chi_gevreyTwo.1.comp
        ((D.A.toContinuousLinearMap.contDiff).comp (by fun_prop))
    have hU : ContDiff ℝ ∞ U := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hχ)
    have hm : Continuous momentumNorm := by
      change Continuous fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
      fun_prop
    have hclosed : IsClosed {q | c * Z * momentumNorm q ≤ ‖G q‖} :=
      isClosed_le (continuous_const.mul hm) hG.continuous.norm
    have hGx : c * Z * momentumNorm x ≤ ‖G x‖ := closure_minimal
      (fun q hq => by
        by_cases h : q = 0
        · subst q
          simp [momentumNorm]
        · exact hden q h hq) hclosed hs
    have hmx : 0 < momentumNorm x := (norm_pos_iff.mpr hx).trans_le (momentumProductNorm_le x)
    have hGpos : 0 < ‖G x‖ := (mul_pos (mul_pos hc hZ) hmx).trans_le hGx
    have hGne := norm_pos_iff.mp hGpos
    have hUbound : ‖U x‖ ≤ |z| := by
      obtain ⟨ha, hb, _⟩ := lastMode_adaptedCutoff_bounds D j x
      change 0 ≤ χ x at ha
      change χ x ≤ 1 at hb
      simp only [U, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_of_le_one_right (abs_nonneg _) hb
    let V := fun q => U q * (Z : ℂ) * L q / G q
    have hV : ContDiffAt ℝ ∞ V x := by
      have hInv : ContDiffAt ℂ ∞ (fun q : ℂ => q⁻¹) (G x) := contDiffAt_inv ℂ hGne
      have hinv := (hInv.restrict_scalars ℝ).comp x hG.contDiffAt
      simp only [V, div_eq_mul_inv]
      exact ((hU.contDiffAt.mul contDiffAt_const).mul hL.contDiffAt).mul hinv
    have hVbound : ‖V x‖ ≤ 1 / 4 := by
      have hLx : ‖L x‖ ≤ ‖D.shell.differential ν‖ * momentumNorm x :=
        ((D.shell.differential ν).le_opNorm x).trans
          (mul_le_mul_of_nonneg_left (momentumProductNorm_le x) (norm_nonneg _))
      simp only [V, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
      apply (div_le_iff₀ hGpos).mpr
      calc
        _ ≤ |z| * Z * (‖D.shell.differential ν‖ * momentumNorm x) := by gcongr
        _ ≤ (c * Z * momentumNorm x) / 4 := by
          linear_combination (Z * momentumNorm x / 4) * hzsmall
        _ ≤ _ := by linarith
    have hlogV : ContDiffAt ℝ ∞ Complex.log (1 + V x) := (Complex.contDiffAt_log (n := ∞)
      (Complex.mem_slitPlane_of_norm_lt_one (hVbound.trans_lt (by norm_num)))).restrict_scalars ℝ
    have hlogU : ContDiffAt ℝ ∞ Complex.log (1 + U x) := (Complex.contDiffAt_log (n := ∞)
      (Complex.mem_slitPlane_of_norm_lt_one (hUbound.trans_lt (hz.trans_lt (by norm_num))))).restrict_scalars ℝ
    have heq : f =ᶠ[𝓝 x] fun q => Complex.log (1 + V q) - Complex.log (1 + U q) := by
      have hn : ∀ᶠ q in 𝓝 x, q ≠ 0 := isOpen_ne.mem_nhds hx
      filter_upwards [hn] with q hq
      have hZne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
      have he : U q * L q / (L q + R q / (Z : ℂ)) = V q := by
        dsimp only [V, G]
        rw [show (Z : ℂ) * L q + R q = (L q + R q / (Z : ℂ)) * (Z : ℂ) by
          rw [add_mul, div_mul_cancel₀ _ hZne, mul_comm (L q)]]
        simp only [div_eq_mul_inv, mul_inv_rev]
        rw [show U q * (Z : ℂ) * L q *
            ((Z : ℂ)⁻¹ * (L q + R q * (Z : ℂ)⁻¹)⁻¹) =
            ((Z : ℂ) * (Z : ℂ)⁻¹) *
              (U q * L q * (L q + R q * (Z : ℂ)⁻¹)⁻¹) by ring,
          mul_inv_cancel₀ hZne, one_mul]
      simp only [f, lastModeGridQuadraticLog, ite_eq_right hq, lastModeGridSmoothLog]
      exact congrArg (fun u => Complex.log (1 + u) - Complex.log (1 + U q)) he
    have hv : ContDiffAt ℝ ∞ (fun q => Complex.log (1 + V q)) x := by
      change ContDiffAt ℝ ∞ (Complex.log ∘ fun q => (1 : ℂ) + V q) x
      exact ContDiffAt.comp x hlogV (contDiffAt_const.add hV)
    have hu : ContDiffAt ℝ ∞ (fun q => Complex.log (1 + U q)) x := by
      change ContDiffAt ℝ ∞ (Complex.log ∘ fun q => (1 : ℂ) + U q) x
      exact ContDiffAt.comp x hlogU (contDiffAt_const.add hU.contDiffAt)
    refine ⟨(hv.sub hu).congr_of_eventuallyEq heq, ?_⟩
    have hdiff : V x - U x = -(U x * R x) / G x := by
      dsimp only [V]
      field_simp [hGne]
      dsimp only [G]
      ring
    have hRdiv : ‖R x‖ / ‖G x‖ ≤ (A / c) * Z⁻¹ * momentumNorm x := by
      apply (div_le_iff₀ hGpos).mpr
      calc
        ‖R x‖ ≤ A * momentumNorm x ^ 2 := hTaylor x
        _ = ((A / c) * Z⁻¹ * momentumNorm x) * (c * Z * momentumNorm x) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hGx (by positivity)
    change ‖f x‖ ≤ _
    rw [heq.self_of_nhds]
    calc
      _ ≤ 2 * ‖V x - U x‖ :=
        witnessLog_one_add_sub_le (hVbound.trans (by norm_num))
          (hUbound.trans (hz.trans (by norm_num)))
      _ = 2 * (‖U x‖ * (‖R x‖ / ‖G x‖)) := by
        rw [hdiff]
        simp only [norm_div, norm_neg, norm_mul, mul_div_assoc]
      _ ≤ 2 * (|z| * ((A / c) * Z⁻¹ * momentumNorm x)) := by gcongr
      _ = _ := by ring
  · have heq : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs] with q hq
      exact lastMode_planarResidual_eq_zero_of_cutoff D Z z j ν q
        (by simpa only [Function.mem_support, not_not] using
          (show q ∉ Function.support χ from fun h => hq (subset_closure h)))
    refine ⟨contDiff_const.contDiffAt.congr_of_eventuallyEq heq, ?_⟩
    change ‖f x‖ ≤ _
    rw [heq.self_of_nhds, norm_zero]
    exact mul_nonneg (by positivity) (momentumNorm_nonneg _)

private theorem lastMode_residual_pullback_of_planar
    (D : AdaptedInfraredCutoffData) (Z z : ℝ) (j : ℕ) (ν : Fin 2)
    (hf : Continuous (fun q => lastModeGridQuadraticLog D Z z j ν q -
      lastModeGridSmoothLog D z j q))
    (hs : ∀ q ≠ 0, ContDiffAt ℝ ∞ (fun q => lastModeGridQuadraticLog D Z z j ν q -
      lastModeGridSmoothLog D z j q) q) :
    Continuous (lastModePeriodicLogResidual D Z z j ν) ∧
      ∀ x, rgFourierProjection x ≠ rgFourierProjection (D.shell.p ν) →
        ContDiffAt ℝ ∞ (fun x => lastModePeriodicLogResidual D Z z j ν
          (rgFourierProjection x)) x := by
  let p := D.shell.p ν
  let f := fun q => lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q
  let F := fun x => lastModePeriodicLogResidual D Z z j ν (rgFourierProjection x)
  let r := 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j
  have hr₀ : 0 ≤ r :=
    mul_nonneg (by positivity) (div_nonneg D.shell.dStar.property.le (by positivity))
  have hr : r < Real.pi :=
    (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell j)
      (by positivity)).trans_lt (lastMode_adaptedCutoff_radius_lt_pi D)
  have he (x : ℝ × ℝ) : F x = f (physicalTorusChartDifference x p) := by
    dsimp only [F, lastModePeriodicLogResidual, f, p]
    rw [lastModeCenteredMomentum_projection_sub]
  have hF (x : ℝ × ℝ) : ContinuousAt F x ∧
      (rgFourierProjection x ≠ rgFourierProjection p → ContDiffAt ℝ ∞ F x) := by
    by_cases hseam : physicalChartFloorCoordinate1 p x = (⌊physicalChartFloorCoordinate1 p x⌋ : ℤ) ∨
        physicalChartFloorCoordinate2 p x = (⌊physicalChartFloorCoordinate2 p x⌋ : ℤ)
    · have hout : ∀ᶠ t in 𝓝 x, r < ‖physicalTorusChartDifference t p‖ := by
        rcases hseam with h | h
        · filter_upwards [physicalTorusChartDifference_firstCoord_eventually_outside
            x p r hr₀ hr h] with t ht
          rw [← Real.norm_eq_abs] at ht
          exact ht.trans_le (norm_fst_le _)
        · filter_upwards [physicalTorusChartDifference_secondCoord_eventually_outside
            x p r hr₀ hr h] with t ht
          rw [← Real.norm_eq_abs] at ht
          exact ht.trans_le (norm_snd_le _)
      have hz : F =ᶠ[𝓝 x] fun _ => (0 : ℂ) := hout.mono fun t ht =>
        (he t).trans (lastMode_planarResidual_eq_zero_of_cutoff D Z z j ν _
          ((lastMode_adaptedCutoff_bounds D j _).2.2 ht))
      have h : ContDiffAt ℝ ∞ F x := contDiff_const.contDiffAt.congr_of_eventuallyEq hz
      exact ⟨h.continuousAt, fun _ => h⟩
    · obtain ⟨m, n, hx, hw⟩ := physicalTorusChartDifference_eventually_affine x p
        (fun h => hseam (Or.inl h)) (fun h => hseam (Or.inr h))
      let g := fun t : ℝ × ℝ => t - p - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
      have hFg : F =ᶠ[𝓝 x] f ∘ g := hw.mono fun t ht => (he t).trans (congrArg f ht)
      have hg : ContDiff ℝ ∞ g := by dsimp [g]; fun_prop
      refine ⟨(hf.continuousAt.comp hg.continuous.continuousAt).congr hFg.symm, fun hne => ?_⟩
      have hq : g x ≠ 0 := by
        have hn : ‖physicalTorusChartDifference x p‖ =
            dist (rgFourierProjection x) (rgFourierProjection p) := by
          rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
        apply norm_pos_iff.mp
        change 0 < ‖x - p - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))‖
        rwa [← hx, hn, dist_pos]
      exact ((hs (g x) hq).comp x hg.contDiffAt).congr_of_eventuallyEq hFg
  refine ⟨?_, fun x hx => (hF x).2 hx⟩
  have hproj : IsQuotientMap rgFourierProjection := by
    let P := 2 * Real.pi
    have h : IsOpenQuotientMap (fun x : ℝ => (x : AddCircle P)) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    exact (h.prodMap h).isQuotientMap
  exact hproj.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun x => (hF x).1)

private theorem lastMode_periodicResidual_regular_of_denominator
    (D : AdaptedInfraredCutoffData) {Z z c A : ℝ} (j : ℕ) (ν : Fin 2)
    (hZ : 0 < Z) (hz : |z| ≤ 1 / 4) (hc : 0 < c) (hA : 0 < A)
    (hsmall : 4 * |z| * ‖D.shell.differential ν‖ ≤ c)
    (hTaylor : ∀ q, ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
      A * momentumNorm q ^ 2)
    (hden : ∀ q : ℝ × ℝ, q ≠ 0 → adaptedInfraredCutoff D j q ≠ 0 →
      c * Z * momentumNorm q ≤ ‖(Z : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) :
    let f := lastModePeriodicLogResidual D Z z j ν
    Continuous f ∧
      (∀ x, rgFourierProjection x ≠ rgFourierProjection (D.shell.p ν) →
        ContDiffAt ℝ ∞ (fun x => f (rgFourierProjection x)) x) ∧
      ∀ k, ‖f k‖ ≤ (2 * (A / c) * Real.sqrt 2) * |z| * Z⁻¹ *
        dist k (rgFourierProjection (D.shell.p ν)) := by
  intro f
  have hs (x : ℝ × ℝ) (hx : x ≠ 0) :=
    lastMode_planarResidual_regular_of_denominator D hZ hz hc j ν hsmall hden hA
      hTaylor hx
  have hcont : Continuous (fun q => lastModeGridQuadraticLog D Z z j ν q -
      lastModeGridSmoothLog D z j q) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      exact lastMode_planarResidual_continuousAt_zero D hZ hz j ν
    · exact (hs x hx).1.continuousAt
  obtain ⟨hcT, hsT⟩ := lastMode_residual_pullback_of_planar D Z z j ν hcont
    (fun q hq => (hs q hq).1)
  refine ⟨hcT, hsT, fun k => ?_⟩
  let p := rgFourierProjection (D.shell.p ν)
  let q := lastModeCenteredMomentum (k - p)
  change ‖lastModeGridQuadraticLog D Z z j ν q -
    lastModeGridSmoothLog D z j q‖ ≤ _
  by_cases hq : q = 0
  · rw [hq, lastModeGridQuadraticLog, ite_eq_left rfl, sub_self, norm_zero]
    positivity
  · refine (hs q hq).2.trans ?_
    have hqnorm := lastModeCenteredMomentum_norm_sub k p
    change ‖q‖ = dist k p at hqnorm
    have hmd := (momentumNorm_le_sqrt_two_mul_productNorm q).trans_eq
      (congrArg (fun x => Real.sqrt 2 * x) hqnorm)
    exact (mul_le_mul_of_nonneg_left hmd (by positivity)).trans_eq (by ring)

/-- For the actual running bulk normalization, the stopped-shell residual
is continuous on the physical Fourier torus and has smooth pullback away
from the Fermi point (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The denominator estimate holds
even for early shells with a non-small relative Taylor correction. -/
theorem LastModeMatchedDispersion.residual_regular_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε > 0, ∃ B > 0, ∀ j : ℕ,
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ ν : Fin 2,
      let f := lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν
      Continuous f ∧
        (∀ x, rgFourierProjection x ≠ rgFourierProjection (M.infrared.shell.p ν) →
          ContDiffAt ℝ ∞ (fun x => f (rgFourierProjection x)) x) ∧
        ∀ k, ‖f k‖ ≤ B * |z j| * (Z j)⁻¹ *
          dist k (rgFourierProjection (M.infrared.shell.p ν)) := by
  obtain ⟨ε, c, hε, hε₁, hc, hεc, hactive⟩ :=
    lastMode_activeDenominator_lower_of_smallHistory M.infrared
  obtain ⟨A, hA, hTaylor⟩ := localDispersion_sub_linear_uniform_quadratic M.infrared.shell
  refine ⟨ε, hε, 2 * (A / c) * Real.sqrt 2, by positivity, ?_⟩
  intro j Z z hzero ν f
  let a : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | n + 1 => z n
  have hZ₀ : Z 0 = 1 := by
    rw [show Z = M.bulk.referenceNormalization from rfl, M.bulk.referenceNormalization_eq_flow,
      M.bulk.flow.referenceNormalization_zero]
  have hstep (k : ℕ) : Z (k + 1) = Z k * (1 + a (k + 1)) := by
    have hZn : Z k ≠ 0 := (M.bulk.referenceNormalization_pos k).ne'
    change Z (k + 1) = Z k * (1 + (Z (k + 1) / Z k - 1))
    field_simp
    ring
  have hz : |z j| ≤ 1 / 4 := (hzero j le_rfl).trans hε₁
  have hZ : 0 < Z j := M.bulk.referenceNormalization_pos j
  have hden (q : ℝ × ℝ) (hq : q ≠ 0) (hχ : adaptedInfraredCutoff M.infrared j q ≠ 0) :
      c * Z j * momentumNorm q ≤ ‖(Z j : ℂ) * linearDispersion M.infrared.shell ν q +
        (localDispersion M.infrared.shell ν q - linearDispersion M.infrared.shell ν q)‖ := by
    have ha (k : ℕ) (hk : k ≤ j) : |a k| ≤ ε := by
      cases k with
      | zero => simpa only [a, abs_zero] using hε.le
      | succ k => exact hzero k (by omega)
    simpa using hactive a Z hZ₀ hstep j ha ν q hq hχ 0 (by simpa using hε.le)
  have hsmall : 4 * |z j| * ‖M.infrared.shell.differential ν‖ ≤ c := by
    calc
      _ ≤ 4 * ε * ‖M.infrared.shell.differential ν‖ := by gcongr; exact hzero j le_rfl
      _ ≤ _ := hεc ν
  exact lastMode_periodicResidual_regular_of_denominator M.infrared j ν hZ hz hc hA
    hsmall (hTaylor ν) hden

/-- The actual quadratic residual is continuous on the Fourier torus,
smooth away from its zero, and has the pointwise majorant of the proof of Proposition 5.37 [`prop:last-mode-source-formula`] with one constant throughout the fixed dressed family. -/
theorem lastMode_residual_regular_of_chart
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε > 0, ∃ B > 0,
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv F.toSmall a →
      D.shell.D = physicalDressedDispersion (F.physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter (F.physicalSetup a) ∧
        D.shell.p 1 = physicalDispersionMinusCenter (F.physicalSetup a)) →
      D.shell.dStar.1 = F.s₀.1 →
      ∀ (Z : ℕ → ℝ), Z 0 = 1 → (∀ k, 0 < Z k) → ∀ j : ℕ,
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ ν : Fin 2,
      let f := lastModePeriodicLogResidual D (Z j) (z j) j ν
      Continuous f ∧
        (∀ x, rgFourierProjection x ≠ rgFourierProjection (D.shell.p ν) →
          ContDiffAt ℝ ∞ (fun x => f (rgFourierProjection x)) x) ∧
        ∀ k, ‖f k‖ ≤ B * |z j| * (Z j)⁻¹ *
          dist k (rgFourierProjection (D.shell.p ν)) := by
  obtain ⟨ε, c, hε, hε₁, hc, hactiveFamily⟩ :=
    lastMode_uniformActiveDenominator_lower_of_smallHistory_of_chart F
  obtain ⟨c₀, A, B, hc₀, hA, hB, hdisp⟩ := lastMode_uniformActiveDispersion_bounds_of_chart F
  refine ⟨ε, hε, 2 * (A / c) * Real.sqrt 2, by positivity, ?_⟩
  intro b D hcoord hSymbol hCenter hscale Z hZ₀ hZpos j z hzero ν f
  obtain ⟨hεc, hactive⟩ := hactiveFamily b D hcoord hSymbol hCenter hscale
  have hTaylor (q : ℝ × ℝ) : ‖localDispersion D.shell ν q -
      linearDispersion D.shell ν q‖ ≤ A * momentumNorm q ^ 2 :=
    (hdisp b D hcoord hSymbol hCenter ν q).2.2.2.1
  let a : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | n + 1 => z n
  have hstep (k : ℕ) : Z (k + 1) = Z k * (1 + a (k + 1)) := by
    have hZn : Z k ≠ 0 := (hZpos k).ne'
    change Z (k + 1) = Z k * (1 + (Z (k + 1) / Z k - 1))
    field_simp
    ring
  have hz : |z j| ≤ 1 / 4 := (hzero j le_rfl).trans hε₁
  have hZ : 0 < Z j := hZpos j
  have hden (q : ℝ × ℝ) (hq : q ≠ 0) (hχ : adaptedInfraredCutoff D j q ≠ 0) :
      c * Z j * momentumNorm q ≤ ‖(Z j : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖ := by
    have ha (k : ℕ) (hk : k ≤ j) : |a k| ≤ ε := by
      cases k with
      | zero => simpa only [a, abs_zero] using hε.le
      | succ k => exact hzero k (by omega)
    simpa using hactive a Z hZ₀ hstep j ha ν q hq hχ 0 (by simpa using hε.le)
  have hsmall : 4 * |z j| * ‖D.shell.differential ν‖ ≤ c := by
    calc
      _ ≤ 4 * ε * ‖D.shell.differential ν‖ := by gcongr; exact hzero j le_rfl
      _ ≤ _ := hεc ν
  exact lastMode_periodicResidual_regular_of_denominator D j ν hZ hz hc hA
    hsmall hTaylor hden

/-- Periodic residual estimates for the matched dispersion. -/
theorem lastMode_residual_regular_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε > 0, ∃ B > 0,
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ j : ℕ,
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ ν : Fin 2,
      let f := lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν
      Continuous f ∧
        (∀ x, rgFourierProjection x ≠ rgFourierProjection (M.infrared.shell.p ν) →
          ContDiffAt ℝ ∞ (fun x => f (rgFourierProjection x)) x) ∧
        ∀ k, ‖f k‖ ≤ B * |z j| * (Z j)⁻¹ *
          dist k (rgFourierProjection (M.infrared.shell.p ν)) := by
  obtain ⟨ε, hε, B, hB, h⟩ := lastMode_residual_regular_of_chart F
  refine ⟨ε, hε, B, hB, ?_⟩
  intro a β δ w Dk M hphys
  have hs := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hphys)
  have hscale : M.infrared.shell.dStar.1 = F.s₀.1 := by
    change M.infrared.shell.dStar.1 = (F.physicalSetup a).s0.1
    simpa only [infraredScale, pow_zero, div_one] using hs
  have hZ₀ : M.bulk.referenceNormalization 0 = 1 := by
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  exact h a M.infrared (lastMode_matchedAdaptedCoordinateEquiv_eq F a M hphys)
    (M.infrared_symbol_eq.trans (congrArg physicalDressedDispersion hphys))
    ⟨M.center_eq.1.trans (M.plus_eq.trans (congrArg physicalDispersionPlusCenter hphys)),
      M.center_eq.2.trans (M.minus_eq.trans (congrArg physicalDispersionMinusCenter hphys))⟩
    hscale M.bulk.referenceNormalization hZ₀ M.bulk.referenceNormalization_pos

/-- The grid error of the actual two-flavour residual is the negative sum
of its centered-cell errors (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The logarithm and the
bulk integral use the same running normalization and physical grid. -/
theorem LastModeMatchedDispersion.residualGrid_eq_neg_cellErrors_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε > 0, ∀ (T : RGTorusShape) {H : ℝ}, rgTorusShapeNorm T ≤ H →
      2 * H < (T.scale : ℝ) → ∀ (y : Fin 3 → ℂ) (j : ℕ),
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (x : FourierTorus → ℝ × ℝ), (∀ k, rgFourierProjection (x k) = k) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f ν q := lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν q -
        lastModeGridSmoothLog M.infrared (z j) j q
      let g := lastModePeriodicLogResidual M.infrared (Z j) (z j) j
      let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
        ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∑ ν : Fin 2, ∫ k, g ν k =
        -(∑ ν : Fin 2, ∑ k ∈ G, lastModeResidualCellError T M.infrared
          (Z j) (z j) j ν (x k)) := by
  obtain ⟨ε, hε, _, _, hreg⟩ := M.residual_regular_of_smallRatios
  refine ⟨ε, hε, ?_⟩
  intro T H hshape hN y j Z z hz x hx _ Γ τ f g G
  have hgrid := lastMode_flavourGrid_sum_eq_centeredReciprocalGrid T y M.infrared.shell.p f
  change (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) =
    ∑ ν : Fin 2, ∑ k ∈ G, g ν k at hgrid
  rw [hgrid, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  exact lastMode_residualGrid_sub_integral_eq_neg_cellErrors T hshape hN y M.infrared
    (Z j) (z j) j ν ((hreg j hz ν).1) x hx

end TiltedIsing.Impl.Transfer
