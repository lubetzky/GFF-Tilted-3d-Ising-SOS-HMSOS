-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceResidualGrid
import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Passing native planar kinetic jets to the periodic reciprocal cells -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Set MeasureTheory Transfer Topology Weak51
open scoped ContDiff Topology

private theorem nativeResidual_localChart
    (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) (hRπ : R < Real.pi)
    (hzero : ∀ q, R < ‖q‖ → f q = 0) (x : ℝ × ℝ) :
    let F := fun t => f (lastModeCenteredMomentum (rgFourierProjection t - rgFourierProjection p))
    (F =ᶠ[𝓝 x] fun _ => (0 : ℂ)) ∨
      ∃ q : ℝ × ℝ, ‖q‖ = dist (rgFourierProjection x) (rgFourierProjection p) ∧
        F =ᶠ[𝓝 x] fun t => f (q + (t - x)) := by
  intro F
  have he (t : ℝ × ℝ) : F t = f (physicalTorusChartDifference t p) := by
    dsimp only [F]
    rw [lastModeCenteredMomentum_projection_sub]
  by_cases hseam : physicalChartFloorCoordinate1 p x = (⌊physicalChartFloorCoordinate1 p x⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p x = (⌊physicalChartFloorCoordinate2 p x⌋ : ℤ)
  · left
    have hout : ∀ᶠ t in 𝓝 x, R < ‖physicalTorusChartDifference t p‖ := by
      rcases hseam with h | h
      · filter_upwards [physicalTorusChartDifference_firstCoord_eventually_outside
          x p R hR hRπ h] with t ht
        rw [← Real.norm_eq_abs] at ht
        exact ht.trans_le (norm_fst_le _)
      · filter_upwards [physicalTorusChartDifference_secondCoord_eventually_outside
          x p R hR hRπ h] with t ht
        rw [← Real.norm_eq_abs] at ht
        exact ht.trans_le (norm_snd_le _)
    exact hout.mono fun t ht => (he t).trans (hzero _ ht)
  · right
    obtain ⟨m, n, hx, hw⟩ := physicalTorusChartDifference_eventually_affine x p
      (fun h => hseam (Or.inl h)) (fun h => hseam (Or.inr h))
    refine ⟨physicalTorusChartDifference x p, ?_, ?_⟩
    · rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
    · filter_upwards [hw] with t ht
      rw [he, ht, hx]
      congr 1
      abel

private theorem nativeResidual_periodicJets
    (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) {R α : ℝ} (hR : 0 ≤ R) (hRπ : R < Real.pi)
    (hα : 0 ≤ α) (hzero : ∀ q, R < ‖q‖ → f q = 0)
    (hCont : Continuous f) (hDiff : ∀ q ≠ 0, ContDiffAt ℝ ∞ f q)
    (hjet : ∀ base v : ℝ × ℝ, base ≠ 0 →
      ‖iteratedDeriv 2 (fun r : ℝ => f (base + r • v)) 0‖ ≤ α * ‖v‖^2 / ‖base‖) :
    let g := fun k : FourierTorus => f (lastModeCenteredMomentum (k - rgFourierProjection p))
    Continuous g ∧
      (∀ q, rgFourierProjection q ≠ rgFourierProjection p →
        ContDiffAt ℝ ∞ (fun q => g (rgFourierProjection q)) q) ∧
      (∀ (x v : ℝ × ℝ) (t : ℝ), rgFourierProjection (x + t • v) ≠ rgFourierProjection p →
        ‖iteratedDeriv 2 (fun r : ℝ => g (rgFourierProjection (x + r • v))) t‖ ≤
          α * ‖v‖^2 / dist (rgFourierProjection (x + t • v)) (rgFourierProjection p)) := by
  intro g
  let F := g ∘ rgFourierProjection
  have hF (x : ℝ × ℝ) : ContinuousAt F x ∧
      (rgFourierProjection x ≠ rgFourierProjection p → ContDiffAt ℝ ∞ F x) := by
    rcases nativeResidual_localChart f p hR hRπ hzero x with hz | ⟨q, hq, he⟩
    · have h : ContDiffAt ℝ ∞ F x := contDiff_const.contDiffAt.congr_of_eventuallyEq hz
      exact ⟨h.continuousAt, fun _ => h⟩
    · let a (t : ℝ × ℝ) := q + (t - x)
      have ha : ContDiff ℝ ∞ a := by dsimp [a]; fun_prop
      refine ⟨(hCont.continuousAt.comp ha.continuous.continuousAt).congr he.symm, fun hn => ?_⟩
      have hnq : q ≠ 0 := norm_pos_iff.mp (hq.symm ▸ dist_pos.mpr hn)
      have hax : a x = q := by simp [a]
      exact ((hax.symm ▸ hDiff q hnq).comp x ha.contDiffAt).congr_of_eventuallyEq he
  have hproj : IsQuotientMap rgFourierProjection := by
    let P := 2 * Real.pi
    have h : IsOpenQuotientMap (fun x : ℝ => (x : AddCircle P)) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    exact (h.prodMap h).isQuotientMap
  refine ⟨hproj.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun x => (hF x).1),
    fun x hx => (hF x).2 hx, ?_⟩
  intro x v t ht
  have hl : Tendsto (fun r : ℝ => x + r • v) (𝓝 t) (𝓝 (x + t • v)) := by
    exact (show ContinuousAt (fun r : ℝ => x + r • v) t from by fun_prop).tendsto
  rcases nativeResidual_localChart f p hR hRπ hzero (x + t • v) with hz | ⟨q, hq, he⟩
  · have he : (fun r : ℝ => g (rgFourierProjection (x + r • v))) =ᶠ[𝓝 t]
        (0 : ℝ → ℂ) := hz.comp_tendsto hl
    rw [he.iteratedDeriv_eq 2, iteratedDeriv_const_zero, norm_zero]
    positivity
  · have ha : (fun r : ℝ => g (rgFourierProjection (x + r • v))) =ᶠ[𝓝 t]
        fun r : ℝ => f (q + (r - t) • v) := by
      refine (he.comp_tendsto hl).trans (Eventually.of_forall fun r => ?_)
      change f (q + (x + r • v - (x + t • v))) = _
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    have hnq : q ≠ 0 := norm_pos_iff.mp (hq.symm ▸ dist_pos.mpr ht)
    have hshift := congrFun (iteratedDeriv_comp_sub_const 2 (fun r : ℝ => f (q + r • v)) t) t
    change iteratedDeriv 2 (fun r : ℝ => f (q + (r - t) • v)) t =
      iteratedDeriv 2 (fun r : ℝ => f (q + r • v)) (t-t) at hshift
    rw [sub_self] at hshift
    rw [ha.iteratedDeriv_eq 2, hshift, ← hq]
    exact hjet q v hnq

/-- Use the planar native kinetic residual bounds directly on the
reciprocal grid. On a coordinate seam the periodic residual vanishes
locally, so the directional estimate requires jets only off its Fermi
point. The final grid error is complex. -/
theorem physicalT3_nativeResidualGrid_le_of_planarJets
    (H lo Imax : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hI : 0 ≤ Imax) :
    ∃ C > 0, ∀ (T : RGTorusShape) (y : Fin 3 → ℂ)
      (D : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ) (w : Fin 2) (α : ℝ),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → 0 ≤ α →
      let s := infraredScale D.shell j
      lo ≤ (T.scale : ℝ) * s → Imax * s < Real.pi →
      let f := physicalT3NativeKineticResidual D j z Z w
      Continuous f →
      (∀ q ≠ 0, ContDiffAt ℝ ∞ f q) →
      (∀ q, ‖f q‖ ≤ α * ‖q‖) →
      (∀ q, Imax * s < ‖q‖ → f q = 0) →
      (∀ q v : ℝ × ℝ, q ≠ 0 →
        ‖iteratedDeriv 2 (fun r : ℝ => f (q + r • v)) 0‖ ≤ α * ‖v‖^2 / ‖q‖) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      let g := physicalT3NativePeriodicKineticResidual D j z Z w
      ‖(∑ k ∈ G, g k) - ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∫ k, g k‖ ≤
        C * α * s := by
  obtain ⟨C, hC, hc⟩ := physicalT3_nativeResidualGrid_le_of_periodicJets H lo Imax hH hlo hI
  refine ⟨C, hC, ?_⟩
  intro T y D j z Z w α hshape hsize hα s hstop hR f hCont hDiff hpoint hzero hjet _ G g
  have hs : 0 ≤ s := div_nonneg D.shell.dStar.property.le (by positivity)
  let p := rgFourierProjection (D.shell.p w)
  obtain ⟨hg, hgd, hhess⟩ := nativeResidual_periodicJets f (D.shell.p w) (mul_nonneg hI hs)
    hR hα hzero hCont hDiff hjet
  have hn (k : FourierTorus) : ‖lastModeCenteredMomentum (k - p)‖ = dist k p :=
    lastModeCenteredMomentum_norm_sub k p
  exact hc T y g p s α hshape hsize hs hα hstop hg hgd
    (fun k => (hpoint _).trans_eq (by rw [hn k]))
    (fun k hk => hzero _ (by rwa [hn k])) hhess

private theorem nativeKineticResidual_zero_of_cutoff (D : AdaptedInfraredCutoffData)
    (j : ℕ) (z Z : ℂ) (w : Fin 2) (q : ℝ × ℝ)
    (hq : nativeAdaptedInfraredCutoff D j q = 0) :
    physicalT3NativeKineticResidual D j z Z w q = 0 := by
  simp [physicalT3NativeKineticResidual, hq]

private theorem nativeKineticResidual_contDiffAt_of_small
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ) (w : Fin 2) (q : ℝ × ℝ)
    (hz : ‖z‖ ≤ 1 / 4) (hL : Z * linearDispersion D.shell w q ≠ 0)
    (hr : ‖(localDispersion D.shell w q - linearDispersion D.shell w q) /
      (Z * linearDispersion D.shell w q)‖ ≤ 1 / 2) :
    ContDiffAt ℝ ∞ (physicalT3NativeKineticResidual D j z Z w) q := by
  let L := linearDispersion D.shell w
  let R := fun x => localDispersion D.shell w x - L x
  let u := fun x => z * (nativeAdaptedInfraredCutoff D j x : ℂ)
  let r := fun x => R x / (Z * L x)
  have hlin : ContDiff ℝ ∞ L := (D.shell.differential w).contDiff
  have hR : ContDiff ℝ ∞ R :=
    (D.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)).sub hlin
  have hχ := nativeAdaptedInfraredCutoff_spec D j
  have hu : ContDiff ℝ ∞ u :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hχ.1)
  have hDen : ContDiffAt ℝ ∞ (fun x => Z * L x) q := (contDiff_const.mul hlin).contDiffAt
  have hInv : ContDiffAt ℂ ∞ (fun w : ℂ => w⁻¹) (Z * L q) := contDiffAt_inv ℂ hL
  have hr' : ContDiffAt ℝ ∞ r q := by
    simp only [r, div_eq_mul_inv]
    exact hR.contDiffAt.mul ((hInv.restrict_scalars ℝ).comp q hDen)
  have hU : ‖u q‖ ≤ 1 / 4 := by
    have hcut := lastMode_adaptedCutoff_bounds (physicalNativeShellChart D) j q
    have hcut' : 0 ≤ nativeAdaptedInfraredCutoff D j q ∧ nativeAdaptedInfraredCutoff D j q ≤ 1 :=
      ⟨hcut.1, hcut.2.1⟩
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcut'.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hcut'.2).trans hz
  have hRlow : (1 / 2 : ℝ) ≤ ‖1 + r q‖ := by
    change ‖r q‖ ≤ 1 / 2 at hr
    linarith [norm_one_add_ge (x := r q)]
  have hRn : 1 + r q ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hRlow)
  have hquot : ‖u q / (1 + r q)‖ < 1 := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hRn), one_mul]
    linarith
  have hrInv : ContDiffAt ℂ ∞ (fun w : ℂ => w⁻¹) (1 + r q) := contDiffAt_inv ℂ hRn
  have hv : ContDiffAt ℝ ∞ (fun x => 1 + u x / (1 + r x)) q := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_const.add (hu.contDiffAt.mul
      ((hrInv.restrict_scalars ℝ).comp q (contDiffAt_const.add hr')))
  have h₁ := ((Complex.contDiffAt_log (n := ∞)
    (Complex.mem_slitPlane_of_norm_lt_one hquot)).restrict_scalars (𝕜 := ℝ)).comp q hv
  have h₂ := ((Complex.contDiffAt_log (n := ∞)
    (Complex.mem_slitPlane_of_norm_lt_one (hU.trans_lt (by norm_num)))).restrict_scalars
    (𝕜 := ℝ)).comp q (contDiffAt_const.add hu.contDiffAt)
  exact h₁.sub h₂

/-- The actual complex curvature part of the kinetic logarithm satisfies
the unnormalized centered-cell grid estimate. The common positive
radius bounds the support and fits within both local dispersion charts.
The kinetic curvature margin is stated on the unscaled shell radius. -/
theorem physicalT3_nativeResidualGrid_le_of_chartBounds
    (H lo Imax M c L U S : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hI : 0 < Imax)
    (hM : 0 < M) (hc : 0 < c) (hL : 0 < L) (hU : 0 ≤ U) (hS : 0 ≤ S) :
    let A := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
    ∃ C > 0, ∀ (D : AdaptedInfraredCutoffData),
      ‖D.A.toContinuousLinearMap‖ ≤ U →
      2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ Imax →
      (∀ x, ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ M) →
      (∀ w q, c * ‖q‖ ≤ ‖linearDispersion D.shell w q‖) →
      (∀ w, ‖D.shell.differential w‖ ≤ L) →
      ∀ (j : ℕ) (z Z : ℂ), ‖z‖ ≤ 1 / 4 → Z ≠ 0 →
      let s := infraredScale D.shell j
      s ≤ S * ‖Z‖ → A * Imax * s ≤ ‖Z‖ / 2 →
      Imax * s < Real.pi →
      (∀ w, Imax * s < shellLocalRadius D.shell.toShellDispersionData w) →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      lo ≤ (T.scale : ℝ) * s → ∀ w : Fin 2,
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      let g := physicalT3NativePeriodicKineticResidual D j z Z w
      ‖(∑ k ∈ G, g k) - ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∫ k, g k‖ ≤
        C * ‖z‖ * ‖Z‖⁻¹ * s := by
  intro A
  obtain ⟨Cj, hCj, hj⟩ := physicalT3_nativeKineticResidual_jets_of_chartBounds
    M c L U Imax S hM hc hL hU hI.le hS
  obtain ⟨Cq, hCq, hquad⟩ := physicalT3_nativeResidualGrid_le_of_planarJets H lo Imax hH hlo hI.le
  refine ⟨Cq * Cj, mul_pos hCq hCj, ?_⟩
  intro D hDA hInv hjet hlin hupper j z Z hz hZ s hsZ hSmall hπ hLocal T y hshape hsize hstop w _ G g
  let α := Cj * ‖z‖ * ‖Z‖⁻¹
  let f := physicalT3NativeKineticResidual D j z Z w
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  have hJ q v (hq : q ≠ 0) (hQ : ‖q‖ ≤ Imax * s) :=
    hj D hDA hjet hlin hupper j z Z hz hZ hsZ hSmall w q v hq
      (hQ.trans_lt (hLocal w)) hQ
  have hzero (q : ℝ × ℝ) (hq : Imax * s < ‖q‖) : f q = 0 := by
    apply nativeKineticResidual_zero_of_cutoff
    exact (lastMode_adaptedCutoff_bounds (physicalNativeShellChart D) j q).2.2
      ((mul_le_mul_of_nonneg_right hInv hs.le).trans_lt hq)
  have hzero₀ : f 0 = 0 := by simp [f, physicalT3NativeKineticResidual, linearDispersion]
  have hpoint (q : ℝ × ℝ) : ‖f q‖ ≤ α * ‖q‖ := by
    by_cases hq₀ : q = 0
    · subst q
      simp [hzero₀]
    by_cases hq : ‖q‖ ≤ Imax * s
    · exact (hJ q 0 hq₀ hq).1
    · rw [hzero q (lt_of_not_ge hq), norm_zero]
      positivity
  have hDiff (q : ℝ × ℝ) (hq₀ : q ≠ 0) : ContDiffAt ℝ ∞ f q := by
    by_cases hq : ‖q‖ ≤ Imax * s
    · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq₀
      have hlow := hlin w q
      have hLpos := (mul_pos hc hqpos).trans_le hlow
      have hLne := norm_pos_iff.mp hLpos
      apply nativeKineticResidual_contDiffAt_of_small D j z Z w q hz (mul_ne_zero hZ hLne)
      have hτ := infrared_quadratic_taylor_bound D.shell.D_gevreyTwo.1 M hM.le hjet (D.shell.p w) q
      have hτ' : ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤ M * ‖q‖^2 := by
        change ‖D.shell.D (D.shell.p w + q) - D.shell.differential w q‖ ≤ _
        simpa only [D.shell.zero, sub_zero, (D.shell.hasDifferential w).fderiv] using hτ
      have hA : M / c ≤ A := by
        dsimp only [A]
        have hpos : 0 ≤ 2 * M * L / c^2 + 2 * M * L^2 / c^3 := by positivity
        linarith only [hpos]
      rw [norm_div, norm_mul]
      calc
        _ ≤ (M * ‖q‖^2) / (‖Z‖ * (c * ‖q‖)) :=
          div_le_div₀ (by positivity) hτ' (by positivity)
            (mul_le_mul_of_nonneg_left hlow hZpos.le)
        _ = (M / c) * ‖q‖ / ‖Z‖ := by field_simp
        _ ≤ (A * Imax * s) / ‖Z‖ := by
          apply div_le_div_of_nonneg_right _ hZpos.le
          rw [mul_assoc]
          exact mul_le_mul hA hq (norm_nonneg _) (by positivity)
        _ ≤ 1 / 2 := (div_le_iff₀ hZpos).mpr (hSmall.trans_eq (by ring))
    · have hzq : f =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
        (continuousAt_const.eventually_lt (continuous_norm.continuousAt (x := q))
          (lt_of_not_ge hq)).mono fun x hx => hzero x hx
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzq
  have hCont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hq : q = 0
    · subst q
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (α + 1), by positivity, fun q hq => ?_⟩
      rw [hzero₀, dist_zero_right]
      rw [dist_zero_right, lt_div_iff₀ (by positivity : 0 < α + 1)] at hq
      exact (hpoint q).trans_lt (by nlinarith [norm_nonneg q])
    · exact (hDiff q hq).continuousAt
  have hjet' (q v : ℝ × ℝ) (hq₀ : q ≠ 0) :
      ‖iteratedDeriv 2 (fun r : ℝ => f (q + r • v)) 0‖ ≤ α * ‖v‖^2 / ‖q‖ := by
    by_cases hq : ‖q‖ ≤ Imax * s
    · exact (hJ q v hq₀ hq).2
    · have h := (show Continuous (fun t : ℝ => ‖q + t • v‖) by fun_prop).continuousAt (x := 0)
      have he : ∀ᶠ t in 𝓝 (0 : ℝ), Imax * s < ‖q + t • v‖ :=
        continuousAt_const.eventually_lt h (by simpa using lt_of_not_ge hq)
      have heq : (fun r : ℝ => f (q + r • v)) =ᶠ[𝓝 (0 : ℝ)] (0 : ℝ → ℂ) :=
        he.mono fun t ht => hzero (q + t • v) ht
      rw [heq.iteratedDeriv_eq 2, iteratedDeriv_const_zero, norm_zero]
      positivity
  exact (hquad T y D j z Z w α hshape hsize hα hstop hπ hCont hDiff hpoint hzero
    hjet').trans_eq (by dsimp [α]; ring)

/-- The native curvature grid errors sum uniformly to the stopping shell.
The allowed inverse wave-function growth is slower than the dyadic
cutoff decay, and the actual outgoing scale is used at every step. -/
theorem physicalT3_nativeResidualGrid_sumError_le_of_chartBounds
    (H lo Imax M c L U S d B a : ℝ)
    (hH : 0 < H) (hlo : 0 < lo) (hI : 0 < Imax)
    (hM : 0 < M) (hc : 0 < c) (hL : 0 < L) (hU : 0 ≤ U)
    (hS : 0 ≤ S) (hd : 0 < d) (hB : 0 < B) (ha₀ : 0 ≤ a) (ha₂ : a < 2) :
    let A := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
    ∃ C > 0, ∀ (D : AdaptedInfraredCutoffData),
      ‖D.A.toContinuousLinearMap‖ ≤ U →
      2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ Imax →
      (∀ x, ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ M) →
      (∀ w q, c * ‖q‖ ≤ ‖linearDispersion D.shell w q‖) →
      (∀ w, ‖D.shell.differential w‖ ≤ L) →
      D.shell.dStar.1 ≤ d →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ) (z Z : ℕ → ℂ) (ε : ℝ),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      0 ≤ ε → ε ≤ 1 / 4 →
      lo ≤ (T.scale : ℝ) * infraredScale D.shell J →
      let s j := infraredScale D.shell (j+1)
      (∀ j < J, ‖z (j+1)‖ ≤ ε ∧ Z j ≠ 0 ∧ ‖Z j‖⁻¹ ≤ B * a^j ∧
        s j ≤ S * ‖Z j‖ ∧ A * Imax * s j ≤ ‖Z j‖ / 2 ∧
        Imax * s j < Real.pi ∧ (∀ w, Imax * s j < shellLocalRadius D.shell.toShellDispersionData w)) →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let f j w q := physicalT3NativeKineticResidual D (j+1) (z (j+1)) (Z j) w q
      let g j w := physicalT3NativePeriodicKineticResidual D (j+1) (z (j+1)) (Z j) w
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      ‖(∑ j ∈ Finset.range J, ∑ i : FiniteVolumeBBFGrid Γ,
        f j i.1 (finiteVolumeBBFGridMomentum Γ τ i)) -
        ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) *
          ∑ j ∈ Finset.range J, ∑ w : Fin 2, ∫ k : FourierTorus, g j w k‖ ≤ C * ε := by
  intro A
  obtain ⟨K, hK, hk⟩ := physicalT3_nativeResidualGrid_le_of_chartBounds H lo Imax M c L U S
    hH hlo hI hM hc hL hU hS
  let t := a / 2
  have ht₀ : 0 ≤ t := div_nonneg ha₀ (by norm_num)
  have ht₁ : t < 1 := by dsimp only [t]; linarith
  refine ⟨K * B * d / (1 - t), div_pos (by positivity) (sub_pos.mpr ht₁), ?_⟩
  intro D hDA hInv hjet hlin hupper hdStar T y J z Z ε hshape hsize hε hεq hstop s hguard Γ τ f g _
  let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
  let V : ℝ := (rgTorusVolume T : ℝ) / (2 * Real.pi)^2
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg D.shell.dStar.property.le (by positivity)
  have hstop' (j : ℕ) (hj : j < J) : lo ≤ (T.scale : ℝ) * s j := by
    refine hstop.trans (mul_le_mul_of_nonneg_left ?_ hN.le)
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hj))
  have hone (j : ℕ) (hj : j ∈ Finset.range J) (w : Fin 2) :
      ‖(∑ k ∈ G, g j w k) - (V : ℂ) * ∫ k : FourierTorus, g j w k‖ ≤
        (K * B * d / 2) * ε * t^j := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨hz, hZ, hWave, hsZ, hSmall, hπ, hlocal⟩ := hguard j hj'
    have hf := hk D hDA hInv hjet hlin hupper (j+1) (z (j+1)) (Z j) (hz.trans hεq)
      hZ hsZ hSmall hπ hlocal T y hshape hsize (hstop' j hj') w
    calc
      _ ≤ K * ‖z (j + 1)‖ * ‖Z j‖⁻¹ * s j := hf
      _ ≤ K * ε * (B * a^j) * (d / (2 : ℝ)^(j+1)) := by
        have hsd : s j ≤ d / (2 : ℝ)^(j+1) := div_le_div_of_nonneg_right hdStar (by positivity)
        gcongr
        exact hs j
      _ = _ := by
        dsimp only [t]
        rw [div_pow, pow_succ]
        field_simp
  have hgrid (j : ℕ) :
      (∑ i : FiniteVolumeBBFGrid Γ, f j i.1 (finiteVolumeBBFGridMomentum Γ τ i)) =
        ∑ w : Fin 2, ∑ k ∈ G, g j w k :=
    lastMode_flavourGrid_sum_eq_centeredReciprocalGrid T y D.shell.p (f j)
  change ‖_ - (V : ℂ) * _‖ ≤ _
  simp_rw [hgrid, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range J, ∑ w : Fin 2, (K * B * d / 2) * ε * t^j :=
      Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => hone j hj w)
    _ = (K * B * d * ε) * ∑ j ∈ Finset.range J, t^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two]
      ring
    _ ≤ (K * B * d * ε) * (1 - t)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← tsum_geometric_of_lt_one ht₀ ht₁]
      exact (summable_geometric_of_lt_one ht₀ ht₁).sum_le_tsum _ (fun j _ => pow_nonneg ht₀ j)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
