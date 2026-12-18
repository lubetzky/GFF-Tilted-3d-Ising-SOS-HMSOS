-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.C3QuarticBootstrap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Liouville

/-! # A common inverse interval for the C.3 quartic limit

§5.7.1 [`sec:sharp-source-flow`]. The bound on the holomorphic limit is uniform
over the chart family. Cauchy's estimate and the mean value theorem then
give real inverse intervals with sizes fixed before the chart is chosen.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

private theorem quarticRealSlice_analytic {F : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ)) : AnalyticAt ℝ (fun t : ℝ => (F t).re) x := by
  exact (Complex.reCLM.analyticAt _).comp (hF.restrictScalars.comp (Complex.ofRealCLM.analyticAt x))

private theorem quarticRealSlice_hasDeriv {F : ℂ → ℂ} {v : ℂ} {x : ℝ}
    (hF : HasDerivAt F v (x : ℂ)) : HasDerivAt (fun t : ℝ => (F t).re) v.re x := by
  have h := Complex.reCLM.hasFDerivAt.comp x
    ((hF.hasFDerivAt.restrictScalars ℝ).comp x Complex.ofRealCLM.hasFDerivAt)
  have H := h.hasDerivAt
  change HasDerivAt (fun t : ℝ => (F t).re) ((1 : ℂ) • v).re x at H
  simpa only [one_smul] using H

private theorem quarticUniformRealEstimates {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 R)) (hF₀ : F 0 = 0)
    (hF₁ : HasDerivAt F 1 0) (hbound : ∀ z ∈ ball 0 R, ‖F z‖ ≤ B) :
    let f := fun t : ℝ => (F t).re
    let C := 2 * B / (R / 4) ^ 2
    f 0 = 0 ∧
      AnalyticOnNhd ℝ f (Icc (-(R / 2)) (R / 2)) ∧
      (∀ x, |x| ≤ R / 2 → |deriv f x - 1| ≤ C * |x|) ∧
      ∀ x, |x| ≤ R / 2 → |f x - x| ≤ C * |x| ^ 2 := by
  intro f C
  let I := Icc (-(R / 2)) (R / 2)
  have hI (x : ℝ) (hx : x ∈ I) : (x : ℂ) ∈ ball 0 R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans_lt (by linarith)
  have ha : AnalyticOnNhd ℝ f I := fun x hx => quarticRealSlice_analytic (hF _ (hI x hx))
  have hd (x : ℝ) (hx : x ∈ I) :
      HasDerivAt f (deriv F (x : ℂ)).re x :=
    quarticRealSlice_hasDeriv ((hF _ (hI x hx)).differentiableAt.hasDerivAt)
  have hdd (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (deriv f) (deriv (deriv F) (x : ℂ)).re x := by
    have h := quarticRealSlice_hasDeriv ((hF.deriv _ (hI x hx)).differentiableAt.hasDerivAt)
    refine h.congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball 0 R :=
      Complex.continuous_ofReal.continuousAt (isOpen_ball.mem_nhds (hI x hx))
    filter_upwards [hnear] with t ht
    exact (quarticRealSlice_hasDeriv ((hF _ ht).differentiableAt.hasDerivAt)).deriv
  have h₂ (x : ℝ) (hx : x ∈ I) : ‖deriv (deriv f) x‖ ≤ C := by
    have hsub : closedBall (x : ℂ) (R / 4) ⊆ ball 0 R := by
      intro z hz
      rw [mem_ball_zero_iff]
      have ht := norm_add_le (z - (x : ℂ)) (x : ℂ)
      rw [sub_add_cancel, ← dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] at ht
      exact ht.trans_lt (by linarith [mem_closedBall.mp hz, abs_le.mpr hx])
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (by positivity : 0 < R / 4)
      (hF.differentiableOn.diffContOnCl_ball hsub)
      (fun z hz => hbound z (hsub (sphere_subset_closedBall hz)))
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hc
    rw [(hdd x hx).deriv, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by simpa [C] using hc)
  have hI₀ : (0 : ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; positivity)
  have hf₀ : f 0 = 0 := by simp [f, hF₀]
  have hf₁ : deriv f 0 = 1 := by
    have h := quarticRealSlice_hasDeriv (x := 0) (by simpa using hF₁)
    exact h.deriv
  have h₁ (x : ℝ) (hx : x ∈ I) : |deriv f x - 1| ≤ C * |x| := by
    have H := (convex_Icc (-(R/2)) (R/2)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hdd t ht).differentiableAt) h₂ hI₀ hx
    simpa only [hf₁, sub_zero, Real.norm_eq_abs] using H
  refine ⟨hf₀, ha, fun x hx => h₁ x (abs_le.mp hx), ?_⟩
  intro x hx
  let J := Icc (-|x|) |x|
  have hJI : J ⊆ I := fun y hy => abs_le.mp ((abs_le.mpr hy).trans hx)
  have hD (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun u => f u - u) (deriv f t - 1) t :=
    (ha _ (hJI ht)).differentiableAt.hasDerivAt.sub (hasDerivAt_id t)
  have hb (t : ℝ) (ht : t ∈ J) : ‖deriv (fun u => f u - u) t‖ ≤ C * |x| := by
    rw [(hD t ht).deriv, Real.norm_eq_abs]
    exact (h₁ t (hJI ht)).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity))
  have H := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hD t ht).differentiableAt) hb
    (abs_le.mp (by simp) : (0 : ℝ) ∈ J) (abs_le.mp le_rfl : x ∈ J)
  simpa only [hf₀, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using H

private theorem quarticRealInverse_of_deriv_ge {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ)
    (hF : AnalyticOnNhd ℝ f (Icc (-r) r)) (h₀ : f 0 = 0)
    (hD : ∀ x ∈ Icc (-r) r, 1 / 2 ≤ deriv f x) :
    InjOn f (Ioo (-r) r) ∧ ∃ inv : ℝ → ℝ, AnalyticOnNhd ℝ inv (Ioo (-(r / 2)) (r / 2)) ∧
      ∀ ell, |ell| < r / 2 → |inv ell| < r ∧ |inv ell| ≤ 2 * |ell| ∧ f (inv ell) = ell := by
  classical
  let I := Icc (-r) r
  let U := Ioo (-r) r
  let V := Ioo (-(r / 2)) (r / 2)
  have hDiff : DifferentiableOn ℝ f I := hF.differentiableOn
  have hcont : ContinuousOn f I := hDiff.continuousOn
  have hgrow {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
      (1 / 2 : ℝ) * (y - x) ≤ f y - f x :=
    (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv hcont
      (hDiff.mono interior_subset) (fun z hz => hD z (interior_subset hz)) x hx y hy hxy
  have hstrict : StrictMonoOn f I := by
    intro x hx y hy hxy
    linarith [hgrow hx hy hxy.le]
  have hI₀ : (0 : ℝ) ∈ I := by constructor <;> linarith
  have hl : f (-r) ≤ -(r / 2) := by
    linarith [hgrow (left_mem_Icc.mpr (by linarith : -r ≤ r)) hI₀ (by linarith : -r ≤ 0)]
  have hh : r / 2 ≤ f r := by
    linarith [hgrow hI₀ (right_mem_Icc.mpr (by linarith : -r ≤ r)) hr.le]
  have hex (ell : V) : ∃ x ∈ U, f x = ell.val := by
    have H := intermediate_value_Ioo (by linarith : -r ≤ r) hcont
    exact H ⟨hl.trans_lt ell.property.1, ell.property.2.trans_le hh⟩
  let inv (ell : ℝ) := if h : ell ∈ V then (hex ⟨ell,h⟩).choose else 0
  have hinv {ell : ℝ} (h : ell ∈ V) : inv ell ∈ U ∧ f (inv ell) = ell := by
    simpa only [inv, dite_eq_left h] using (hex ⟨ell,h⟩).choose_spec
  refine ⟨hstrict.injOn.mono Ioo_subset_Icc_self, ⟨inv, ?_, ?_⟩⟩
  · intro ell h
    obtain ⟨hx, he⟩ := hinv h
    have ha := hF _ (Ioo_subset_Icc_self hx)
    have hn : deriv f (inv ell) ≠ 0 := by nlinarith only [hD _ (Ioo_subset_Icc_self hx)]
    let localInv := ha.hasStrictDerivAt.localInverse f (deriv f (inv ell)) (inv ell) hn
    have hA : AnalyticAt ℝ localInv ell := he ▸ ha.analyticAt_localInverse hn
    have hbase : localInv ell = inv ell := by
      calc
        localInv ell = localInv (f (inv ell)) := congrArg localInv he.symm
        _ = inv ell := (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
    have hR : ∀ᶠ t in 𝓝 ell, f (localInv t) = t :=
      he ▸ ha.hasStrictDerivAt.eventually_right_inverse hn
    apply hA.congr
    have hloc : ∀ᶠ t in 𝓝 ell, localInv t ∈ U := by
      apply hA.continuousAt
      rw [hbase]
      exact isOpen_Ioo.mem_nhds hx
    filter_upwards [isOpen_Ioo.mem_nhds h, hloc, hR] with t ht ht' hrt
    exact hstrict.injOn (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self (hinv ht).1)
      (hrt.trans (hinv ht).2.symm)
  · intro ell h
    obtain ⟨hx, he⟩ := hinv (abs_lt.mp h)
    have hb : |inv ell| ≤ 2 * |ell| := by
      rcases le_total 0 (inv ell) with hp | hn
      · rw [abs_of_nonneg hp]
        linarith [hgrow hI₀ (Ioo_subset_Icc_self hx) hp, le_abs_self ell]
      · rw [abs_of_nonpos hn]
        linarith [hgrow (Ioo_subset_Icc_self hx) hI₀ hn, neg_le_abs ell]
    exact ⟨abs_lt.mpr hx, hb, he⟩

/-- The holomorphic limits of the actual C.3 quartics give the real coupling
selection on one interval, when their complex bound and real slice are
uniform in the chart. The inverse covers both signs of the matched quartic. -/
theorem packet7C3CouplingSelection_of_uniformQuarticLimit {ι : Type*}
    (D : ι → TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hLimit : ∀ i, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧
      F 0 = 0 ∧ HasDerivAt F 1 0 ∧ (∀ z ∈ ball 0 R, ‖F z‖ ≤ B) ∧
      ∀ x : ℝ, |x| < R →
        (∀ j, (packet7C3Quartic (D i) x j).im = 0) ∧
        Tendsto (packet7C3Quartic (D i) x) atTop (𝓝 (F x))) :
    Packet7C3NativeCouplingSelection D := by
  let C := 2 * B / (R / 4) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  let r := min (R / 2) (1 / (2 * C))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r ≤ R / 2 := min_le_left _ _
  refine ⟨r, r / 2, max C 2, hr, by positivity, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro i
  obtain ⟨F, ha, hz, hF₁, hBnd, hlim⟩ := hLimit i
  let f (x : ℝ) := (F x).re
  obtain ⟨hf₀, hf, hD, hquad⟩ := quarticUniformRealEstimates hR hB ha hz hF₁ hBnd
  have hFI : AnalyticOnNhd ℝ f (Icc (-r) r) :=
    hf.mono fun x hx => abs_le.mp ((abs_le.mpr hx).trans hrR)
  have hlower (x : ℝ) (hx : x ∈ Icc (-r) r) : 1 / 2 ≤ deriv f x := by
    have hn := abs_le.mpr hx
    have h := hD x (hn.trans hrR)
    have hsmall : C * |x| ≤ 1 / 2 := by
      calc
        _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (hn.trans (min_le_right _ _)) hC.le
        _ = _ := by field_simp
    linarith [(abs_le.mp (h.trans hsmall)).1]
  obtain ⟨hinj, inv, hi, hsel⟩ := quarticRealInverse_of_deriv_ge hr f hFI hf₀ hlower
  have ht (x : ℝ) (hx : |x| < r) :
      (∀ j, (packet7C3Quartic (D i) x j).im = 0) ∧
        Tendsto (packet7C3Quartic (D i) x) atTop (𝓝 (f x : ℂ)) := by
    obtain ⟨him, hl⟩ := hlim x (hx.trans_le (hrR.trans (by linarith)))
    have hz : (F x).im = 0 := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hl)
      (tendsto_const_nhds.congr fun j => (him j).symm)
    have he : (f x : ℂ) = F x := Complex.ext (by simp [f]) (by simpa using hz.symm)
    exact ⟨him, he.symm ▸ hl⟩
  refine ⟨f, inv, hFI.mono Ioo_subset_Icc_self, hi, hinj, ?_, ?_⟩
  · intro x hx
    exact ⟨(hquad x (hx.le.trans hrR)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), ht x hx⟩
  · intro ell hell
    obtain ⟨hx, hb, he⟩ := hsel ell hell
    exact ⟨hx, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)), he,
      by simpa only [he] using (ht (inv ell) hx).2⟩

/-- The ordinary increment estimate on the restarted quartics gives a
holomorphic limit with derivative one at zero, as well as a real analytic
coupling selection on common intervals. All constants in the increment
estimate are chosen before the chart and depth. -/
theorem packet7C3CouplingSelection_of_prefixIncrementInequality {ι : Type*}
    (D : ι → TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) {a b A C ε R : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hR : 0 < R)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * R ≤ ε)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (packet7C3ComplexQuartic (D i) j) (ball 0 R))
    (hLinear : ∀ i j, HasDerivAt (packet7C3ComplexQuartic (D i) j) 1 0)
    (hReal : ∀ i j (g : ℝ), |g| < R → (packet7C3Quartic (D i) g j).im = 0)
    (hInitial : ∀ i g, g ∈ ball (0 : ℂ) R → ‖packet7C3ComplexQuartic (D i) 0 g‖ ≤ A * ‖g‖)
    (hStep : ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j, (∀ k ≤ j, ‖packet7C3ComplexQuartic (D i) k g‖ ≤ ε) →
      ‖packet7C3ComplexQuartic (D i) (j + 1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
        C * (‖g‖ + ‖packet7C3ComplexQuartic (D i) j g‖ ^ 2) * a ^ j +
        C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) *
          ‖packet7C3ComplexQuartic (D i) (k + 1) g - packet7C3ComplexQuartic (D i) k g‖) :
    Packet7C3NativeCouplingSelection D ∧
      ∀ i, ∃ F inv : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧
        TendstoUniformlyOn (packet7C3ComplexQuartic (D i)) F atTop (ball 0 R) ∧
        F 0 = 0 ∧ HasDerivAt F 1 0 ∧ AnalyticAt ℂ inv 0 ∧
        (∀ᶠ g in 𝓝 0, inv (F g) = g) ∧ (∀ᶠ ell in 𝓝 0, F (inv ell) = ell) := by
  have hLimit i := packet7C3QuarticLimit_of_prefixIncrementInequality (D i) ha ha' hb hba hA hC hε hR
    hfeedback hsmall (hAnalytic i) (hLinear i) (hInitial i) (hStep i)
  refine ⟨packet7C3CouplingSelection_of_uniformQuarticLimit D hR
    (show 0 < 1 + ε by linarith) ?_, hLimit⟩
  intro i
  obtain ⟨F, inv, hF, hU, hz, hF₁, _, _, _⟩ := hLimit i
  refine ⟨F, hF, hz, hF₁, ?_, ?_⟩
  · intro g hg
    have hgr : ‖g‖ ≤ R := (mem_ball_zero_iff.mp hg).le
    have hworking : (A + 2 * C * (1 + ε * A) / (1 - a)) * ‖g‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hgr (by positivity)).trans hsmall
    have hstage (j : ℕ) : ‖packet7C3ComplexQuartic (D i) j g‖ ≤ ε :=
      (packet7C3_quarticBootstrap_of_prefixIncrementInequality (fun k => packet7C3ComplexQuartic (D i) k g)
        ha ha' hb hba hA hC hε (norm_nonneg g) (hInitial i g hg) hfeedback hworking (hStep i g hg) j).1
    exact (le_of_tendsto (hU.tendstoLocallyUniformlyOn.tendsto_at hg).norm
      (Eventually.of_forall hstage)).trans (by linarith)
  · intro g hg
    have hgr : (g : ℂ) ∈ ball 0 R := by
      simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hg
    exact ⟨fun j => hReal i j g hg, hU.tendstoLocallyUniformlyOn.tendsto_at hgr⟩

/-- The same conclusion when the increment estimate needs only the current quartic guard. -/
theorem packet7C3CouplingSelection_of_incrementInequality {ι : Type*}
    (D : ι → TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) {a b A C ε R : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 ≤ b) (hba : b < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hR : 0 < R)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * R ≤ ε)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (packet7C3ComplexQuartic (D i) j) (ball 0 R))
    (hLinear : ∀ i j, HasDerivAt (packet7C3ComplexQuartic (D i) j) 1 0)
    (hReal : ∀ i j (g : ℝ), |g| < R → (packet7C3Quartic (D i) g j).im = 0)
    (hInitial : ∀ i g, g ∈ ball (0 : ℂ) R → ‖packet7C3ComplexQuartic (D i) 0 g‖ ≤ A * ‖g‖)
    (hStep : ∀ i g, g ∈ ball (0 : ℂ) R → ∀ j, ‖packet7C3ComplexQuartic (D i) j g‖ ≤ ε →
      ‖packet7C3ComplexQuartic (D i) (j + 1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
        C * (‖g‖ + ‖packet7C3ComplexQuartic (D i) j g‖ ^ 2) * a ^ j +
        C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) *
          ‖packet7C3ComplexQuartic (D i) (k + 1) g - packet7C3ComplexQuartic (D i) k g‖) :
    Packet7C3NativeCouplingSelection D ∧
      ∀ i, ∃ F inv : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧
        TendstoUniformlyOn (packet7C3ComplexQuartic (D i)) F atTop (ball 0 R) ∧
        F 0 = 0 ∧ HasDerivAt F 1 0 ∧ AnalyticAt ℂ inv 0 ∧
        (∀ᶠ g in 𝓝 0, inv (F g) = g) ∧ (∀ᶠ ell in 𝓝 0, F (inv ell) = ell) :=
  packet7C3CouplingSelection_of_prefixIncrementInequality D ha ha' hb hba hA hC hε hR
    hfeedback hsmall hAnalytic hLinear hReal hInitial (fun i g hg j hj => hStep i g hg j (hj j le_rfl))

end TiltedIsing.Impl.Reference
