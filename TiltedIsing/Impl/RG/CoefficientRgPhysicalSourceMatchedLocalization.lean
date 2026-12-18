-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedReadout
import Mathlib.Tactic

/-! # Localized source contraction on the causal matched shell -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- The common dimensionless bound for the centered mass of a selected
marked term, retaining the degree factorials before counting selections. -/
@[expose] noncomputable def sourceRGLocalizedDatumBound
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (s L c₁ cΓ C b : ℝ) (N : Fin (r + 1) → ℝ) : ℝ :=
  (renormalizedExternalExtractionCost d.external *
    ((Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => d.degree v + 2 - d.retained v)) : ℝ) *
      ((cΓ * s) ^ (d.pairs - r) * ((4 * L + 2) * (2 / b ^ 2) *
        (∏ v, N v) * (max C c₁ * s) ^ r)))) /
    ∏ v, ((d.degree v + 2).factorial : ℝ)

/-- At each actual causal shell on a fixed chart, the selected normalized
contraction of the localized marked bilinear is controlled by the child
masses. The same constants bound the spectral pairing and the absolutely
convergent local readout. The degree and color enumeration is still to be
applied (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_localizedDatum_of_causal
    (D : AdaptedInfraredCutoffData) (hcut : (D.shell.dStar : ℝ) ≤ 1) :
    ∃ ε κ c₁ cΓ C : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      ∀ {κFlow ρ K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρ),
        O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
        ∀ j,
          let s := infraredScale D.shell j
          let g := sourceRGPairing D O.normalizedShells j
          let L := max 1 (2 * ‖jetAdaptedMomentumInverse D‖)
          ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
            (root : Fin (r + 1)) (order : Fin 2 ≃ Fin (d.family.words root).length)
            (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
            {b : ℝ}, 0 < b →
            ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ),
              CoefficientRgCenteredColorInputs d root pivot κ s b U N →
              let F := jetKernelOneStepAlternatingContraction (q := d.pairs)
                (n := d.external) d.family g.value (sourceRGRawLocalizedBilinearInput d root order U)
              let M := sourceRGLocalizedDatumBound d s L c₁ cΓ C b N
              (∀ {R : ℝ}, R ≤ L * s → ∀ φ : JetLowFamily R d.external,
                ‖(d.external.factorial : ℂ)⁻¹ *
                  ∑ α, ∑' x, F α x * ∏ t, φ.jetValue t (α t) (x t)‖ ≤
                  (L ^ (2 * d.external) * (s ^ 2 * M)) *
                    ∏ t, ∑ v : Fin 4, ∫ q, ‖(φ t v).density q‖ ∂(φ t v).spectralMeasure) ∧
              (∀ label : Fin d.external → Fin 4,
                let w : Fin d.external → JetLeg := fun t => (label t, JetMultiIndex.zero)
                Summable (F w) ∧ ‖∑' x, F w x‖ / (d.external.factorial : ℝ) ≤
                  s ^ 2 * M) := by
  obtain ⟨ε, κ, c₁, cΓ, C, hε, hκ, hc₁, hcΓ, hC, hshell⟩ :=
    matchedBulkFlow_rescaledCenteredShell_of_causal D
  refine ⟨ε, κ, c₁, cΓ, C, hε, hκ, hc₁, hcΓ, hC, ?_⟩
  intro κFlow ρ K O hflow hnorm hsmall j s g L r d root order pivot b hb U N hU F M
  obtain ⟨S, hD, hrow⟩ := hshell O hflow hnorm hsmall j
  let R₀ := 2 * ‖jetAdaptedMomentumInverse D‖ * s
  have hs : s ≤ 1 := (infraredScale_le_dStar D.shell j).trans hcut
  have hL : 1 ≤ L := le_max_left _ _
  have hLs : 0 ≤ L * s := mul_nonneg (zero_le_one.trans hL) S.scale_pos.le
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) S.scale_pos.le
  have hR₀L : R₀ ≤ L * s := mul_le_mul_of_nonneg_right (le_max_right _ _) S.scale_pos.le
  have hM (q : Fin d.external → ℂ) (hq : ∀ t, ‖q t‖ ≤ L * s) :
      Summable (sourceRGCenteredColorMass g κ s d root (order 0) (order 1) q U) ∧
        (∑' v, sourceRGCenteredColorMass g κ s d root (order 0) (order 1) q U v) ≤ M := by
    have h := sourceRGCenteredColorMass_le_of_inputs S hC.le hb d root pivot
      (order 0) (order 1) q hLs hR₀ (zero_le_one.trans hL) hq le_rfl hR₀L hD U N hU
      (fun h y v black u => hrow d.family h root pivot y v black u)
    simpa only [M, sourceRGLocalizedDatumBound, d.capacity, d.length] using h
  constructor
  · intro R hR φ
    exact d.localizedAlternatingPairing_norm_le_of_centeredMass g S hs root order U pivot
      hb.le hU hL hR φ (fun q hq => hM q (fun t => (hq t).trans hR))
  · intro label
    exact d.localizedZeroMomentumReadout_of_centeredMass g S hs root order U pivot
      hb.le hU label (hM 0 (by simpa only [Pi.zero_apply, norm_zero] using fun _ => hLs))

end TiltedIsing.Impl.RG
