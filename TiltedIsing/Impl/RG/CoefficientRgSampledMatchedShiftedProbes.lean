-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteReadouts
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Sampled kinetic and quartic readouts on the shifted finite grid -/

public section

namespace TiltedIsing.Impl.RG

open Filter Asymptotics
open scoped Topology

/-- Secants between two near-zero probes recover the derivative even
when the shifted finite grid does not contain zero. Both probes are
bounded on the spacing scale, and their normalized displacement tends
to the desired direction. The two signed finite errors are measured on
the same scale as that displacement. -/
theorem tendsto_signedSecant_of_shiftedProbes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {L : E →L[ℝ] ℂ} (hf : HasFDerivAt f L 0)
    (u : ℕ → ℝ) (q₀ q₁ : ℕ → E) (F₀ F₁ : ℕ → ℂ)
    (hu : ∀ᶠ N in atTop, u N ≠ 0)
    (hq₀ : Tendsto q₀ atTop (𝓝 0)) (hq₁ : Tendsto q₁ atTop (𝓝 0))
    (hb₀ : q₀ =O[atTop] u) (hb₁ : q₁ =O[atTop] u) (v : E)
    (hdir : Tendsto (fun N => (u N)⁻¹ • (q₁ N - q₀ N)) atTop (𝓝 v))
    (hF₀ : (fun N => F₀ N - f (q₀ N)) =o[atTop] u)
    (hF₁ : (fun N => F₁ N - f (q₁ N)) =o[atTop] u) :
    Tendsto (fun N => (F₁ N - F₀ N) / (u N : ℂ)) atTop (𝓝 (L v)) := by
  let e (q : E) := f q - f 0 - L q
  have he : e =o[𝓝 0] (fun q : E => q) := by
    simpa only [sub_zero] using hf.isLittleO
  have h₀ : (fun N => e (q₀ N)) =o[atTop] u := (he.comp_tendsto hq₀).trans_isBigO hb₀
  have h₁ : (fun N => e (q₁ N)) =o[atTop] u := (he.comp_tendsto hq₁).trans_isBigO hb₁
  have herror : (fun N => F₁ N - F₀ N - L (q₁ N - q₀ N)) =o[atTop] u := by
    have h := (hF₁.sub hF₀).add (h₁.sub h₀)
    convert h using 1
    funext N
    simp only [e, map_sub]
    ring
  have herrorC : (fun N => F₁ N - F₀ N - L (q₁ N - q₀ N)) =o[atTop]
      (fun N => (u N : ℂ)) := by
    exact herror.trans_le (fun N => (Complex.norm_real (u N)).ge)
  have hratio := herrorC.tendsto_div_nhds_zero
  have hL : Tendsto (fun N => L (q₁ N - q₀ N) / (u N : ℂ)) atTop (𝓝 (L v)) := by
    apply ((L.continuous.tendsto v).comp hdir).congr
    intro N
    simp [div_eq_mul_inv, mul_comm, Complex.real_smul]
  apply (by simpa only [zero_add] using hratio.add hL :
    Tendsto (fun N => (F₁ N - F₀ N - L (q₁ N - q₀ N)) / (u N : ℂ) +
      L (q₁ N - q₀ N) / (u N : ℂ)) atTop (𝓝 (L v))).congr'
  filter_upwards [hu] with N _
  rw [← add_div, sub_add_cancel]

/-- Signed finite probes need only approach zero on the shifted grid.
The kinetic row is a secant of two coefficients of the same retained
interaction. The quartic uses four ordered external labels. For the
integration at shell two take `j = 2`. The conclusion uses the outgoing
half-chart units before the field rescaling (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.unrescaledReadouts_tendsto_of_shiftedProbes
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal)
    (j : ℕ) (u : ℕ → ℝ) (q₀ q₁ : ℕ → ℝ × ℝ) (q₄ : ℕ → Fin 4 → ℝ × ℝ)
    (F₀ F₁ F₄ : ℕ → ℂ) (L₂ : (ℝ × ℝ) →L[ℝ] ℂ)
    (hu : ∀ᶠ N in atTop, u N ≠ 0)
    (hq₀ : Tendsto q₀ atTop (𝓝 0)) (hq₁ : Tendsto q₁ atTop (𝓝 0))
    (hq₄ : Tendsto q₄ atTop (𝓝 0))
    (hb₀ : q₀ =O[atTop] u) (hb₁ : q₁ =O[atTop] u)
    (hdir : Tendsto (fun N => (u N)⁻¹ • (q₁ N - q₀ N)) atTop (𝓝 (jetMomentumBasis 0)))
    (hζ : O.prescribedHistory.normalization j ≠ 0) :
    let K := coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction (j + 1)
    let f (q : ℝ × ℝ) := K.symbol 1 (jetQuadraticLabels 0) (fun _ => q)
    let f₄ := K.symbol 3 id
    HasFDerivAt f L₂ 0 → ContinuousAt f₄ 0 →
    (fun N => F₀ N - f (q₀ N)) =o[atTop] u →
    (fun N => F₁ N - f (q₁ N)) =o[atTop] u →
    Tendsto (fun N => F₄ N - f₄ (q₄ N)) atTop (𝓝 0) →
    let W := sourceRGGaussianStep D O.normalizedShells j
      (sourceRGSampledSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j)
    let ζ := O.prescribedHistory.normalization j
    let l := W.localReadout (infraredScale (criticalHalfCutoff D).shell (j + 1))
    let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
    Tendsto (fun N => ((ζ * ((F₁ N - F₀ N) / (u N : ℂ))) / L).re) atTop
      (𝓝 ((l.slope 0 0 / L).re)) ∧
    Tendsto (fun N => (ζ ^ 2 * F₄ N).re) atTop (𝓝 l.quartic.re) := by
  intro K f f₄ hf hf₄ hF₀ hF₁ hF₄
  have h₂ := tendsto_signedSecant_of_shiftedProbes hf u q₀ q₁ F₀ F₁ hu hq₀ hq₁ hb₀ hb₁
    (jetMomentumBasis 0) hdir hF₀ hF₁
  have hline : HasDerivAt (fun t : ℝ => f (t • jetMomentumBasis 0)) (L₂ (jetMomentumBasis 0)) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (jetMomentumBasis 0)
    simp only [id_eq, one_smul] at h
    exact hf.comp_hasDerivAt_of_eq 0 h (zero_smul ℝ _).symm
  have hlocal₂ : (O.flow.action.action (j + 1)).localPart.slope 0 0 = L₂ (jetMomentumBasis 0) := by
    rw [O.localReadout_eq_of_causal hO (j + 1)]
    exact hline.deriv
  have hlocal₄ : (O.flow.action.action (j + 1)).localPart.quartic = f₄ 0 := by
    rw [O.localReadout_eq_of_causal hO (j + 1)]
    rfl
  have h₄ : Tendsto F₄ atTop (𝓝 (f₄ 0)) := by
    simpa only [sub_add_cancel, zero_add, Function.comp_apply] using
      hF₄.add (hf₄.tendsto.comp hq₄)
  exact O.unrescaledReadouts_tendsto_of_normalized hO j
    (fun N => (F₁ N - F₀ N) / (u N : ℂ)) F₄ hζ
    (hlocal₂.symm ▸ h₂) (hlocal₄.symm ▸ h₄)

end TiltedIsing.Impl.RG
