-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferencePrefixScaling
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2ReadoutScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceSampledOutput
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceRatios
import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Uniform physical S2 transfer using the signed prefixes -/

public section

open Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- The common adapted-chart bounds supply the full reference shell
properties used in the prefix comparison (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgComplexReferenceShellBounds_uniform_of_chart
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    (M I S : ℝ) (hM : 0 < M) (hI : 0 < I) (hS : 0 < S)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (D i).shell.dStar.val ≤ S) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ i (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
        SourceRGShellBounds (D i) k κ c₁ cΓ (criticalComplexShells (D i) z true k) := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, htree⟩ :=
    coefficientRgComplexReferencePairing_uniform_of_chart D χ hχ hprofile M I S
      hM hI hS hmap hinv hscale
  obtain ⟨_, _, _, _, hjet⟩ :=
    coefficientRgComplexReferenceShell_jets_of_chart D χ hχ hprofile M I hM hI hmap hinv
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, fun i z k hz => ?_⟩
  have he : criticalComplexShells (D i) z true k =
      criticalComplexShells (D i) (fun _ => z k) true k := by
    funext w q
    rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
  refine ⟨⟨fun w => jetWickAdaptedRunningMultiplier_support (D i) k w _ _ _ true, ?_⟩, ?_⟩
  · rw [he]
    exact htree i (z k) hz k
  · rw [he]
    exact fun w n => (hjet i k w (z k) hz).1.of_le (by simp)

/-- On the shared adapted interior, a signed canonical comparison
gives both normalization readouts when the base plus slope is a scalar
multiple of the base kinetic jet (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem JetKernel.ReferenceSymbolScalingAt.readouts_of_baseSlope
    {D D₀ : AdaptedInfraredCutoffData} {j : ℕ}
    {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p}
    (h : JetKernel.ReferenceSymbolScalingAt D D₀ j K K₀)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK₀ : K₀.FiniteAt κ ρ (infraredScale D₀.shell (j + 1)))
    (c : ℂ) (hslope : ∀ i, (K₀.localReadout (infraredScale D₀.shell (j + 1))).slope 0 i =
      c * linearDispersion D₀.shell 0 (jetMomentumBasis i)) :
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap| /
      |LinearMap.det D₀.A.toLinearEquiv.toLinearMap|
    criticalReferenceScalarReadout D j K = criticalReferenceScalarReadout D₀ j K₀ ∧
      (K.localReadout (infraredScale D.shell (j + 1))).quartic.re =
        Δ * (K₀.localReadout (infraredScale D₀.shell (j + 1))).quartic.re := by
  intro Δ
  let T := D.A.trans D₀.A.symm
  let b := jetQuadraticLabels 0
  have hpos : 0 < 2 * infraredScale D₀.shell j :=
    mul_pos (by norm_num) (div_pos D₀.shell.dStar.property (by positivity))
  have hcontinuous : Continuous (fun q => momentumNorm (D.A q)) :=
    (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D.A.continuous
  have hnear : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), momentumNorm (D.A q) < 2 * infraredScale D₀.shell j :=
    hcontinuous.continuousAt.eventually_lt continuousAt_const (by
      rw [map_zero]; simpa [momentumNorm] using hpos)
  apply coefficientRgReferenceReadouts_scaling_of_symbols D D₀ j hκ hρ hK₀ c Δ hslope
  · filter_upwards [hnear] with q hq
    have hm : ∑ i, infraredPhysicalMomenta D₀.shell.p b (fun _ => T q) i = 0 := by
      rw [jetPhysicalMomentum_sum]
      have hz : ∑ i, referenceFlavorCharge (b i) = 0 := by decide
      rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hz, zero_add]
      simp [b, jetQuasiMomentum, Fin.sum_univ_two, jetQuadraticLabels,
        jetLabelSign, jetBlackLabel, jetWhiteLabel]
    have hv : ∀ i : Fin 2, momentumNorm (D₀.A ((fun _ => T q) i)) < 2 * infraredScale D₀.shell j := by
      intro i
      simpa only [T, ContinuousLinearEquiv.trans_apply, D₀.A.apply_symm_apply] using hq
    have he := h 0 b (fun _ => T q) hv hm
    have hcancel : (D₀.A.trans D.A.symm ∘ (fun _ : Fin 2 => T q)) = fun _ => q := by
      funext i
      simp [T]
    change K.symbol 1 b (D₀.A.trans D.A.symm ∘ fun _ => T q) =
      (Δ : ℂ) ^ (0 : ℕ) * K₀.symbol 1 b (fun _ => T q) at he
    rw [hcancel, pow_zero, one_mul] at he
    exact he
  · have hz : ∑ i, infraredPhysicalMomenta D₀.shell.p (id : Fin 4 → Fin 4) 0 i = 0 := by
      rw [jetPhysicalMomentum_sum]
      have hc : ∑ i : Fin 4, referenceFlavorCharge i = 0 := by decide
      rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hc, zero_add]
      simp [jetQuasiMomentum]
    have he := h 2 id 0 (fun _ => by simpa [momentumNorm] using hpos) hz
    change K.symbol 3 id (D₀.A.trans D.A.symm ∘ (0 : Fin 4 → ℝ × ℝ)) =
      (Δ : ℂ) ^ (1 : ℕ) * K₀.symbol 3 id 0 at he
    rw [show D₀.A.trans D.A.symm ∘ (0 : Fin 4 → ℝ × ℝ) = 0 from
      funext fun _ => (D₀.A.trans D.A.symm).map_zero, pow_one] at he
    exact he

/-- The compact-uniform S2 estimate on the actual physical charts.
The prefix comparison uses the same prescribed scalar history on
both charts. Only the common kinetic form on the physical base chart
is needed for the scalar readout (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_baseSlope
    (hS2 : S2) {X : Type*} (D : X → AdaptedInfraredCutoffData) (i₀ : X)
    (w₀ : LiquidHoneycombWeights) (F₀ : DressedDispersionSourceFastFamily)
    (y₀ : DressedSourceParameter F₀.s₀.val F₀.bStar)
    (hsource : F₀.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w₀)
    (hchart : S2PhysicalChart F₀ y₀ (D i₀))
    (hscale : ∀ i, (D i).shell.dStar = (D i₀).shell.dStar)
    (hprofile : ∀ i, (D i).shell.chi = (D i₀).shell.chi)
    {m M κ₀ c₁ cΓ r₀ : ℝ} (hm : 0 < m) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hr₀ : 0 < r₀)
    (hdet : ∀ i, m ≤ |LinearMap.det (D i).A.toLinearEquiv.toLinearMap|)
    (hdet' : ∀ i, |LinearMap.det (D i).A.toLinearEquiv.toLinearMap| ≤ M)
    (hS : ∀ i (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D i) k κ₀ c₁ cΓ (criticalComplexShells (D i) z true k))
    (hbase : ∀ t : ℝ, |t| ≤ r₀ → ∀ j,
      let l : ℕ → ℝ := fun _ => t
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D i₀) l)
      let U := criticalCanonicalReferenceUnrescaled (D i₀) l R.z j
      ∃ c : ℂ, ∀ k, (U.localReadout (infraredScale (D i₀).shell (j + 1))).slope 0 k =
        c * linearDispersion (D i₀).shell 0 (jetMomentumBasis k)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i t, |t| ≤ ε → ∀ j,
      |normalizedPureReferenceBeta (D i) (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  let det i := |LinearMap.det (D i).A.toLinearEquiv.toLinearMap|
  let L := max 1 (M / det i₀)
  have hL := zero_lt_one.trans_le (le_max_left (1 : ℝ) (M / det i₀))
  have hΔ i : det i / det i₀ ≤ L :=
    (div_le_div_of_nonneg_right (hdet' i) (hm.trans_le (hdet i₀)).le).trans (le_max_right _ _)
  have hden : 0 < ‖linearDispersion (D i₀).shell 0 (jetMomentumBasis 0)‖ := by
    apply norm_pos_iff.mpr
    intro he
    change (D i₀).shell.differential 0 (jetMomentumBasis 0) = 0 at he
    have hb : jetMomentumBasis 0 = 0 :=
      ((D i₀).shell.differential_bijective 0).1 (he.trans (map_zero _).symm)
    simp [jetMomentumBasis] at hb
  obtain ⟨rR, C, hrR, hC, hR⟩ :=
    coefficientRgCanonicalReferenceRatios_of_shellControl (fun (_ : Unit) => D i₀)
      (1 / 96) κ₀ c₁ cΓ _ (by norm_num) hκ₀ hc₁ hcΓ hden (fun _ => le_rfl) (by
        intro _ z k hz hzk
        rw [criticalCanonicalReferencePairing_eq_complex _ z hz k]
        exact (hS i₀ (fun i => (z i : ℂ)) k (by simpa [Real.norm_eq_abs] using hzk)).1.2)
  obtain ⟨rS, hrS, hsymbol⟩ := criticalComplexCanonicalUnrescaled_referenceSymbolScalingAt hκ₀ hc₁ hcΓ
  obtain ⟨κ, ρ, rF, B, hκ, _, hρ, hrF, _, hfiniteness⟩ :=
    coefficientRgComplexReferenceOutput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  let r := min r₀ (min rR (min (Real.sqrt ((1 / 96) / C)) (min (rS / L) rF)))
  have hr : 0 < r := lt_min hr₀ (lt_min hrR (lt_min
    (Real.sqrt_pos.mpr (div_pos (by norm_num) hC)) (lt_min (div_pos hrS hL) hrF)))
  refine coefficientRgPhysicalReferenceBeta_uniform_of_S2_and_causalReadoutScaling hS2 D i₀
    w₀ F₀ y₀ hsource hchart hm hr hdet ?_
  intro i t ht Δ l l₀ R₀ U U₀ j
  obtain ⟨ht₀, htR, htRatio, htS, htF⟩ :
      |t| ≤ r₀ ∧ |t| ≤ rR ∧ |t| ≤ Real.sqrt ((1 / 96) / C) ∧ |t| ≤ rS / L ∧ |t| ≤ rF := by
    simpa only [r, le_min_iff] using ht
  have hsmall : C * |t| ^ 2 ≤ 1 / 96 := by
    have hh := pow_le_pow_left₀ (abs_nonneg t) htRatio 2
    rw [Real.sq_sqrt (by positivity)] at hh
    simpa only [mul_comm (|t| ^ 2) C] using (le_div_iff₀ hC).mp hh
  obtain ⟨hZ, hratio⟩ := hR () l₀ |t| (abs_nonneg t) htR (fun _ => le_rfl)
  have hz (k : ℕ) : |R₀.z k| ≤ 1 / 96 := by
    cases k with
    | zero => simp [R₀.z_zero]
    | succ k =>
      have h := hratio k
      change |R₀.Z (k + 1) / R₀.Z k - 1| ≤ _ at h
      rw [(R₀.step k).2, mul_comm, mul_div_cancel_right₀ _ (hZ k).ne', add_sub_cancel_left] at h
      exact h.trans hsmall
  let z k := (R₀.z k : ℂ)
  let e := L * |t|
  have hz' (k : ℕ) : ‖z k‖ ≤ 1 / 96 := by simpa [z, Real.norm_eq_abs] using hz k
  have he : e ≤ rS := by
    rw [show e = |t| * L by exact mul_comm _ _]
    exact (le_div_iff₀ hL).mp htS
  have hLt : |t| ≤ e := le_mul_of_one_le_left (abs_nonneg t) (le_max_left _ _)
  have hΔpos : 0 < Δ := div_pos (hm.trans_le (hdet i)) (hm.trans_le (hdet i₀))
  have hte : ‖((Δ * t : ℝ) : ℂ)‖ ≤ e := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hΔpos]
    exact mul_le_mul_of_nonneg_right (hΔ i) (abs_nonneg t)
  have hs := hsymbol (D i) (D i₀) (hscale i) (hprofile i) (fun _ => (t : ℂ)) z j e
    (mul_nonneg hL.le (abs_nonneg t)) he (fun _ _ => by simpa [Real.norm_eq_abs] using hLt)
    (fun _ _ => by simpa only [Complex.ofReal_mul] using hte) (fun k _ => hz' k)
    (fun k _ => hS i z k (hz' k)) (fun k _ => hS i₀ z k (hz' k))
  have hU : U j = criticalComplexCanonicalUnrescaled (D i)
      (criticalComplexPureHistory (fun _ => ((Δ * t : ℝ) : ℂ)))
      (JetKernel.zero (D i).shell.p) z true j :=
    criticalCanonicalReferenceUnrescaled_eq_complex (D i) l R₀.z R₀.z_zero j
  have hU₀ : U₀ j = criticalComplexCanonicalUnrescaled (D i₀)
      (criticalComplexPureHistory (fun _ => (t : ℂ)))
      (JetKernel.zero (D i₀).shell.p) z true j :=
    criticalCanonicalReferenceUnrescaled_eq_complex (D i₀) l₀ R₀.z R₀.z_zero j
  have hUscale : JetKernel.ReferenceSymbolScalingAt (D i) (D i₀) j (U j) (U₀ j) := by
    rw [hU, hU₀]
    exact (by simpa only [Complex.ofReal_mul] using hs)
  have hF : (U₀ j).FiniteAt κ ρ (infraredScale (D i₀).shell (j + 1)) := by
    rw [hU₀]
    exact (hfiniteness (D i₀) (fun _ => (t : ℂ)) z j |t| (abs_nonneg t) htF
      (fun _ _ => by simp [Real.norm_eq_abs]) (fun k _ => hz' k)
      (fun k _ => (hS i₀ z k (hz' k)).1.2)).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨c, hc⟩ := hbase t ht₀ j
  exact hUscale.readouts_of_baseSlope hκ (zero_lt_one.trans_le hρ) hF c hc

end TiltedIsing.Impl.RG
