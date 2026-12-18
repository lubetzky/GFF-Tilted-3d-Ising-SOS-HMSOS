-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticSubtraction
public import TiltedIsing.Impl.RG.CoefficientRgReferenceTaylorPhases
public import TiltedIsing.Impl.RG.CriticalFlowCausalReference
import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelPlaneWaveReconstruction
import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
import Mathlib.Tactic

/-! # Linear chart transport through the Taylor counterterms -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The quartic remainder scales with the incoming quartic symbol
when both chart tests belong to their slow carriers. The origin value
is subtracted at the same ordering of the retained legs in each chart
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledTrim_quartic_symbolScaling_of_inputScaling
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ)
    {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hK₀ : K₀.FiniteAt κ ρ (infraredScale D₀.shell j))
    (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ)
    (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (c : ℂ) :
    let U := @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j
    let U₀ := @JetKernel.trim (jetF54SamplingKernel D₀) _ K₀ D₀.shell j
    let r := jetEnlargedSamplingRadius D j
    let r₀ := jetEnlargedSamplingRadius D₀ j
    U.FiniteAt κ ρ (infraredScale D.shell j) →
    U₀.FiniteAt κ ρ (infraredScale D₀.shell j) →
    JetPhysicalCarrier D.shell.p r α (T ∘ q) → (∃ i, momentumNorm (T (q i)) < r) →
    JetPhysicalCarrier D₀.shell.p r₀ α q → (∃ i, momentumNorm (q i) < r₀) →
    InfraredReciprocalMomentum (jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero))) →
    InfraredReciprocalMomentum (jetWordMomentum D₀.shell.p (fun i => (α i, JetMultiIndex.zero))) →
    K.symbol 3 α (T ∘ q) = c * K₀.symbol 3 α q →
    K.symbol 3 α 0 = c * K₀.symbol 3 α 0 →
    U.symbol 3 α (T ∘ q) = c * U₀.symbol 3 α q := by
  intro U U₀ r r₀ hU hU₀ hq hqi hq₀ hqi₀ hc hc₀ hsymbol hzero
  rw [coefficientRgSampledTrim_quartic_symbol_sub_origin_of_interior D j hκ hρ hK
      α (T ∘ q) hU hq hqi hc,
    coefficientRgSampledTrim_quartic_symbol_sub_origin_of_interior D₀ j hκ hρ hK₀
      α q hU₀ hq₀ hqi₀ hc₀, hsymbol, hzero, mul_sub]

private theorem referenceSampledTrim_quadratic_sub_taylor
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (w : Fin 2) (q : ℝ × ℝ) :
    let s := infraredScale D.shell j
    let r := jetEnlargedSamplingRadius D j
    let U := @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j
    let F (k : ℝ × ℝ) := K.symbol 1 (jetQuadraticLabels w) (fun _ => k)
    U.FiniteAt κ ρ s → momentumNorm q < r →
      U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
        F q - (F 0 + deriv (fun t : ℝ => F (t • q)) 0) := by
  intro s r U F hU hq
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let J := JetKernel.localize D.shell.p s (K.localReadout s)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hr := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hπ : r < Real.pi := by
    change jetEnlargedSamplingRadius D j < Real.pi
    linarith [hr.2, Real.pi_pos]
  have hl : (sourceRGRemainder s K).LowEquivalent r U :=
    sourceRGRemainder_lowEquivalent_sampledTrim D j hκ hρ hK hK (fun _ _ _ => rfl)
  have hrem := sourceRGRemainder_finiteAt_of_finiteAt hs hK
  let z : ℂ := ⟨q.1, q.2⟩
  have hc : JetPhysicalCarrier D.shell.p r (jetQuadraticLabels w) (fun _ => q) :=
    jetPhysicalCarrier_quadratic w q hq.le
  have hsym : (sourceRGRemainder s K).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      U.symbol 1 (jetQuadraticLabels w) (fun _ => q) := by
    exact hl.symbol_eq_of_first_interior hr.1 hπ hrem hU hκ.le hρ hs 0 _
      (fun _ => z) hc (by simpa only [z, jetComplexCoordinates_norm] using hq)
  have hJ : J.FiniteAt κ ρ s := JetKernel.localize_finiteAt D.shell.p κ ρ s _
  have hpoly : J.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      F 0 + deriv (fun t : ℝ => F (t • q)) 0 := by
    rw [hK.quadratic_symbolLine_deriv_eq_slope hκ hρ hs]
    unfold J
    rw [JetKernel.localize_quadratic_symbol, Fin.sum_univ_two]
    have hmass : (s : ℂ) * (K.localReadout s).nu w = F 0 := by
      change (s : ℂ) * (K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ)) = _
      rw [← mul_div_assoc, mul_comm (s : ℂ),
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
      rfl
    rw [hmass]
    simp only [jetMomentumCoordinate, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    ring
  rw [← hsym]
  change (K.add (J.smul (-1))).symbol 1 (jetQuadraticLabels w) (fun _ => q) = _
  rw [hK.symbol_add (hJ.smul (-1)) hκ.le hρ hs 0, J.symbol_smul, hpoly]
  ring

/-- Linear recharting acts on the two-leg Taylor polynomial by the
chain rule at zero. The actual trim therefore obeys the given
symbol scaling at interior momenta of both charts. This compares
the slope along the transformed physical direction, including when
the chart differentials differ (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledTrim_quadratic_symbolScaling_of_inputScaling
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ)
    {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hK₀ : K₀.FiniteAt κ ρ (infraredScale D₀.shell j))
    (w : Fin 2) (q : ℝ × ℝ) (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (c : ℂ) :
    let U := @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j
    let U₀ := @JetKernel.trim (jetF54SamplingKernel D₀) _ K₀ D₀.shell j
    let F (k : ℝ × ℝ) := K.symbol 1 (jetQuadraticLabels w) (fun _ => k)
    let F₀ (k : ℝ × ℝ) := K₀.symbol 1 (jetQuadraticLabels w) (fun _ => k)
    U.FiniteAt κ ρ (infraredScale D.shell j) →
    U₀.FiniteAt κ ρ (infraredScale D₀.shell j) →
    momentumNorm (T q) < jetEnlargedSamplingRadius D j →
    momentumNorm q < jetEnlargedSamplingRadius D₀ j →
    (fun k => F (T k)) =ᶠ[𝓝 0] (fun k => c * F₀ k) →
    F (T q) = c * F₀ q →
    U.symbol 1 (jetQuadraticLabels w) (fun _ => T q) =
      c * U₀.symbol 1 (jetQuadraticLabels w) (fun _ => q) := by
  intro U U₀ F F₀ hU hU₀ hq hq₀ hnear he
  have hzero : F 0 = c * F₀ 0 := by
    have h := mem_of_mem_nhds hnear
    change F (T 0) = c * F₀ 0 at h
    simpa only [map_zero] using h
  have hline : Tendsto (fun t : ℝ => t • q) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t • q) 0 :=
      (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • q)).continuousAt
    simpa only [zero_smul] using h.tendsto
  have hderiv : (fun t : ℝ => F (t • T q)) =ᶠ[𝓝 0] (fun t : ℝ => c * F₀ (t • q)) := by
    filter_upwards [hnear.comp_tendsto hline] with t ht
    change F (T (t • q)) = c * F₀ (t • q) at ht
    rwa [map_smul] at ht
  have hs₀ : 0 < infraredScale D₀.shell j := div_pos D₀.shell.dStar.property (by positivity)
  rw [referenceSampledTrim_quadratic_sub_taylor D j hκ hρ hK w (T q) hU hq,
    referenceSampledTrim_quadratic_sub_taylor D₀ j hκ hρ hK₀ w q hU₀ hq₀]
  change F (T q) - (F 0 + deriv (fun t : ℝ => F (t • T q)) 0) =
    c * (F₀ q - (F₀ 0 + deriv (fun t : ℝ => F₀ (t • q)) 0))
  rw [he, hzero, hderiv.deriv_eq, deriv_const_mul c
    (hK₀.symbolLine_differentiableAt_zero hκ hρ hs₀ 0 _ _)]
  ring

/-- An adapted quadratic symbol identity and a quartic origin identity
give the scalar and quartic comparisons used by the causal reference
normalization. The base plus slope has the common kinetic form, so
the scalar quotient agrees across distinct coordinate bases
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgReferenceReadouts_scaling_of_symbols
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ)
    {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK₀ : K₀.FiniteAt κ ρ (infraredScale D₀.shell (j + 1)))
    (c : ℂ) (Δ : ℝ) :
    let L := K.localReadout (infraredScale D.shell (j + 1))
    let L₀ := K₀.localReadout (infraredScale D₀.shell (j + 1))
    let T := D₀.A.symm.toContinuousLinearMap.comp D.A.toContinuousLinearMap
    (∀ i, L₀.slope 0 i = c * linearDispersion D₀.shell 0 (jetMomentumBasis i)) →
    (fun u => K.symbol 1 (jetQuadraticLabels 0) (fun _ => u)) =ᶠ[𝓝 0]
      (fun u => K₀.symbol 1 (jetQuadraticLabels 0) (fun _ => T u)) →
    K.symbol 3 id 0 = (Δ : ℂ) * K₀.symbol 3 id 0 →
    criticalReferenceScalarReadout D j K = criticalReferenceScalarReadout D₀ j K₀ ∧
      L.quartic.re = Δ * L₀.quartic.re := by
  intro L L₀ T hslope hnear hquartic
  let b := jetMomentumBasis 0
  let q := T b
  have ht : Tendsto (fun t : ℝ => t • b) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t • b) 0 :=
      (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • b)).continuousAt
    simpa only [zero_smul] using h.tendsto
  have hline : (fun t : ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => t • b)) =ᶠ[𝓝 0]
      (fun t : ℝ => K₀.symbol 1 (jetQuadraticLabels 0) (fun _ => t • q)) := by
    filter_upwards [hnear.comp_tendsto ht] with t h
    change K.symbol 1 (jetQuadraticLabels 0) (fun _ => t • b) =
      K₀.symbol 1 (jetQuadraticLabels 0) (fun _ => T (t • b)) at h
    rw [map_smul] at h
    exact h
  have hderiv := hline.deriv_eq
  rw [hK₀.quadratic_symbolLine_deriv_eq_slope hκ hρ
    (div_pos D₀.shell.dStar.property (by positivity))] at hderiv
  change L.slope 0 0 = (q.1 : ℂ) * L₀.slope 0 0 + (q.2 : ℂ) * L₀.slope 0 1 at hderiv
  have hlinear : linearDispersion D₀.shell 0 q =
      (q.1 : ℂ) * linearDispersion D₀.shell 0 (jetMomentumBasis 0) +
        (q.2 : ℂ) * linearDispersion D₀.shell 0 (jetMomentumBasis 1) := by
    have hq : q = q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1 := by
      simp [jetMomentumBasis]
    change D₀.shell.differential 0 q = _
    conv_lhs => rw [hq, map_add, map_smul, map_smul]
    rfl
  have hmap : linearDispersion D₀.shell 0 q = linearDispersion D.shell 0 b := by
    rw [linearDispersion_eq_referenceIsotropicDirac, linearDispersion_eq_referenceIsotropicDirac]
    change referenceIsotropicDirac 0 (D₀.A (D₀.A.symm (D.A b))) = _
    rw [D₀.A.apply_symm_apply]
  have hres : L.slope 0 0 = c * linearDispersion D.shell 0 b := by
    rw [← hmap, hlinear, hderiv, hslope, hslope]
    ring
  have hne (A : AdaptedInfraredCutoffData) : linearDispersion A.shell 0 b ≠ 0 := by
    change A.shell.differential 0 b ≠ 0
    intro h
    have hb : b = 0 := (A.shell.differential_bijective 0).1 (h.trans (map_zero _).symm)
    simpa [b, jetMomentumBasis] using hb
  constructor
  · change (L.slope 0 0 / linearDispersion D.shell 0 b).re =
      (L₀.slope 0 0 / linearDispersion D₀.shell 0 b).re
    rw [hres, hslope, mul_div_cancel_right₀ _ (hne D), mul_div_cancel_right₀ _ (hne D₀)]
  · change (K.symbol 3 id 0).re = Δ * (K₀.symbol 3 id 0).re
    rw [hquartic, Complex.mul_re]
    simp

end TiltedIsing.Impl.RG
