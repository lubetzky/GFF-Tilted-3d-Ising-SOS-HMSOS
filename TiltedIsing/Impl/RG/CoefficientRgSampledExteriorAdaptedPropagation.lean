-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickIntegration
public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorAdaptedForms
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryStepBudget
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Propagation on the adapted regions of the sampled shell recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff ENNReal

/-- The same smooth shell acts on either representative of the incoming
low forms. The incoming tests and the smooth shell lie in the adapted region.
The outgoing forms use the next adapted region and the same field normalization
(§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGGaussianStep_normalize_lowEquivalentOn_of_shellBounds
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hρ : 0 < ρ)
    (S : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (ζ : ℂ) {K L : JetKernel D.shell.p}
    (hKL : K.LowEquivalentOn (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j) L)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (hL : L.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x) :
    ((sourceRGGaussianStep D shells j K).normalize ζ).LowEquivalentOn
      (jetEnlargedSamplingRadius D (j + 1)) (jetAdaptedLowRegion D (j + 1)) ((sourceRGGaussianStep D shells j L).normalize ζ) := by
  obtain ⟨⟨hsupp, ⟨G⟩⟩, hsm⟩ := S
  let g := fun k => sourceRGShellPairing D (shells k)
  have hs : 0 < infraredScale D.shell j :=
    div_pos D.shell.dStar.property (by positivity)
  have hchart := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).2
  have hπ : jetEnlargedSamplingRadius D j < Real.pi := by linarith [Real.pi_pos]
  have hstep : jetEnlargedSamplingRadius D (j + 1) ≤ jetEnlargedSamplingRadius D j := by
    unfold jetEnlargedSamplingRadius
    rw [infraredScale_succ]
    gcongr
    linarith
  have hF (w : Fin 2) : ContDiff ℝ ∞ (shells j w) := contDiff_infty.mpr (hsm w)
  have hsupport (w : Fin 2) (q : ℂ) (hq : shells j w (q.re, q.im) ≠ 0) :
      q ∈ jetAdaptedLowRegion D j := (hsupp w hq).2
  have hRX (q : ℂ) (hq : q ∈ jetAdaptedLowRegion D j) :
      ‖q‖ ≤ jetEnlargedSamplingRadius D j := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      jetAdaptedLowRegion_subset_enlargedBall D j hq
  exact (jetWickCanonicalIntegration_lowEquivalentOn j g hπ hstep
    (isCompact_jetAdaptedLowRegion D j) hRX (jetAdaptedLowRegion_antitone D (Nat.le_succ j))
    (shells j) hF hsupport rfl hρ G hreserve K L hKL x hx hsmall hK hL).normalize ζ

/-- The adapted region contains a positive circular neighborhood of
zero inside its enclosing radius. -/
private theorem exists_closedBall_subset_jetAdaptedLowRegion
    (D : AdaptedInfraredCutoffData) (j : ℕ) :
    ∃ r > 0, r ≤ jetEnlargedSamplingRadius D j ∧
      Metric.closedBall (0 : ℂ) r ⊆ jetAdaptedLowRegion D j := by
  let f := fun q : ℂ => momentumNorm (D.A (q.re, q.im))
  have hf : Continuous f :=
    (by fun_prop [momentumNorm] : Continuous momentumNorm).comp
      (D.A.continuous.comp (by fun_prop))
  have hs : 0 < 2 * infraredScale D.shell j :=
    mul_pos (by norm_num) (div_pos D.shell.dStar.property (by positivity))
  have h0 : (0 : ℂ) ∈ {q | f q < 2 * infraredScale D.shell j} := by
    change momentumNorm (D.A ((0 : ℂ).re, (0 : ℂ).im)) < _
    rw [Complex.zero_re, Complex.zero_im, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
    simpa [momentumNorm] using hs
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hf continuous_const) 0 h0
  let R := jetEnlargedSamplingRadius D j
  have hR : 0 < R := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
  refine ⟨min (e / 2) R, lt_min (half_pos he) hR, min_le_right _ _, ?_⟩
  intro q hq
  have hb : q ∈ Metric.ball (0 : ℂ) e :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self he))) hq
  exact le_of_lt (hball hb)

/-- A positive inner ball of the adapted equivalence gives symbol
equality near zero, sufficient for all zero-momentum Taylor readouts. -/
theorem JetKernel.LowEquivalentOn.symbolEquivalent_near_zero_of_finiteAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (h : K.LowEquivalentOn (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j) L)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s) :
    ∃ r > 0, K.SymbolEquivalent r L := by
  obtain ⟨r, hr, hrR, hrX⟩ := exists_closedBall_subset_jetAdaptedLowRegion D j
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := r
      radius_pos := hr
      separated := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact (mul_le_mul_of_nonneg_left hrR (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
            (jetEnlargedSamplingRadius_separated D j)
        · rw [momentumTorusDistance_comm]
          exact (mul_le_mul_of_nonneg_left hrR (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
            (jetEnlargedSamplingRadius_separated D j)
        · exact (hab rfl).elim }
  have hsmall : W.radius < Real.pi / 2 := by
    change r < Real.pi / 2
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).2]
  exact ⟨r, hr, (h.lowEquivalent_of_inner_ball hrR hrX).symbolEquivalent_of_finiteAt
    W hsmall hK hL hκ hρ hs⟩

/-- Trimming preserves the adapted equivalence of finite kernels,
using their identical Taylor subtractions at the center. -/
theorem jetF54_trim_lowEquivalentOn_of_finiteAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (h : K.LowEquivalentOn (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j) L) :
    (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j).LowEquivalentOn
      (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j)
      (@JetKernel.trim (jetF54SamplingKernel D) _ L D.shell j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell j
  let R := jetEnlargedSamplingRadius D j
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := R
      radius_pos := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
      separated := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact jetEnlargedSamplingRadius_separated D j
        · rw [momentumTorusDistance_comm]
          exact jetEnlargedSamplingRadius_separated D j
        · exact (hab rfl).elim }
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨r, hr, he⟩ := h.symbolEquivalent_near_zero_of_finiteAt D j hκ.le hρ hs hK hL
  have hRead := he.localReadout_eq hr s
  let J := (JetKernel.localize D.shell.p s (K.localReadout s)).smul (-1)
  have hJ : J.FiniteAt κ ρ s := (JetKernel.localize_finiteAt _ _ _ _ _).smul _
  have hsubK : (K.trim D.shell j).LowEquivalent R (K.add J) :=
    jetF54_trim_subtraction D j W hK hκ hρ hs le_rfl
  have hsubL : (L.trim D.shell j).LowEquivalent R (L.add J) := by
    have he := jetF54_trim_subtraction D j W hL hκ hρ hs le_rfl
    change (L.trim D.shell j).LowEquivalent R
      (L.add ((JetKernel.localize D.shell.p s (L.localReadout s)).smul (-1))) at he
    rwa [← hRead] at he
  intro n φ hφ hX
  exact (hsubK n φ hφ).trans ((h.add_of_finiteAt (fun _ _ _ _ => rfl) hK hL hJ hJ
    hκ.le hρ hs n φ hφ hX).trans (hsubL n φ hφ).symm)

private theorem sampledSourceFreeInput_eq_local_add_trim
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (U : JetKernel D.shell.p) (j : ℕ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    sourceRGSampledSourceFreeInput D g A U j =
      (JetKernel.localize D.shell.p (infraredScale D.shell j) (A.localCoefficients j)).add
        ((coefficientRgSampledIntegratedKernel D g A U j).trim D.shell j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  cases j with
  | zero => rfl
  | succ k =>
    exact congrArg (fun R => (JetKernel.localize D.shell.p (infraredScale D.shell (k + 1))
      (A.localCoefficients (k + 1))).add R)
      ((sourceRGIntegration D g).irrelevantFlow_succ D.shell A U k)

private theorem finiteAt_of_local_add
    {p : Fin 2 → ℝ × ℝ} {κ ρ s : ℝ} (hs : 0 ≤ s) (K : JetKernel p)
    (a : JetLocalCoefficients)
    (h : ((JetKernel.localize p s a).add K).FiniteAt κ ρ s) : K.FiniteAt κ ρ s := by
  have hsub := h.add ((JetKernel.localize_finiteAt p κ ρ s a).smul (-1)) hs
  convert hsub using 1
  apply JetKernel.ext_value
  funext n b x
  change _ = (JetKernel.localize p s a).value n b x + K.value n b x +
    -1 * (JetKernel.localize p s a).value n b x
  ring

/-- Two sampled representatives of the same initial low form give the same
low forms throughout a prescribed history, under the normal-summation
bounds for their actual sampled inputs. The comparison uses only a single
seed identity and the bulk Wick congruence at each step (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgSampledIntegratedKernel_lowEquivalentOn_of_initial
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (U V : JetKernel D.shell.p)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hInitial : U.LowEquivalentOn (jetEnlargedSamplingRadius D 0) (jetAdaptedLowRegion D 0) V)
    (hFinite : ∀ j, let s := infraredScale D.shell j
      (coefficientRgSampledIntegratedKernel D g A U j).FiniteAt κ ρ s ∧
      (coefficientRgSampledIntegratedKernel D g A V j).FiniteAt κ ρ s)
    (hShell : ∀ j, SourceRGShellBounds D j κ c₁ cΓ (g j))
    (hInput : ∀ j, let s := infraredScale D.shell j
      ∃ x : ℝ, 0 ≤ x ∧ c₁ / cΓ * x ≤ 1 ∧
        (sourceRGSampledSourceFreeInput D g A U j).normAt κ ρ s ≤ ENNReal.ofReal x ∧
        (sourceRGSampledSourceFreeInput D g A V j).normAt κ ρ s ≤ ENNReal.ofReal x) :
    ∀ j, (coefficientRgSampledIntegratedKernel D g A U j).LowEquivalentOn
      (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j)
      (coefficientRgSampledIntegratedKernel D g A V j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro j
  induction j with
  | zero => exact hInitial
  | succ j ih =>
    obtain ⟨x, hx, hsmall, hnU, hnV⟩ := hInput j
    obtain ⟨hU, hV⟩ := hFinite j
    let s := infraredScale D.shell j
    let Uj := coefficientRgSampledIntegratedKernel D g A U j
    let Vj := coefficientRgSampledIntegratedKernel D g A V j
    let L := JetKernel.localize D.shell.p s (A.localCoefficients j)
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hIU := sampledSourceFreeInput_eq_local_add_trim D g A U j
    have hIV := sampledSourceFreeInput_eq_local_add_trim D g A V j
    have htrimU : (Uj.trim D.shell j).FiniteAt κ ρ s :=
      finiteAt_of_local_add hs.le _ _ (hIU ▸ hnU.trans_lt ENNReal.ofReal_lt_top)
    have htrimV : (Vj.trim D.shell j).FiniteAt κ ρ s :=
      finiteAt_of_local_add hs.le _ _ (hIV ▸ hnV.trans_lt ENNReal.ofReal_lt_top)
    have hTrim := jetF54_trim_lowEquivalentOn_of_finiteAt D j hκ hρ hU hV ih
    have hLF : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
    have hSame : L.LowEquivalentOn (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j) L :=
      fun _ _ _ _ => rfl
    have hCong := hSame.add_of_finiteAt hTrim hLF hLF htrimU htrimV hκ.le hρ hs
    have hInputCompare : (sourceRGSampledSourceFreeInput D g A U j).LowEquivalentOn
        (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j)
        (sourceRGSampledSourceFreeInput D g A V j) := by
      rw [hIU, hIV]
      exact hCong
    rw [coefficientRgSampledIntegratedKernel_succ, coefficientRgSampledIntegratedKernel_succ]
    exact sourceRGGaussianStep_normalize_lowEquivalentOn_of_shellBounds D g j hρ (hShell j)
      hreserve (A.normalization j) hInputCompare hx hsmall hnU hnV

end TiltedIsing.Impl.RG
