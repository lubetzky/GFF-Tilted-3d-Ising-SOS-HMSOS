-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCappedShell
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedLocalization
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingCount
import Mathlib.Tactic

/-! # Contracted bilinear remainder on the causal matched shells -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- On a fixed adapted chart, the actual causal shell supplies the Gram,
displacement and selected-row inputs of the physical bilinear remainder
bound. The coefficients are in the outgoing normalized fields, with a
single spatial exponent and threshold for all matched histories and
scales on the chart (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_physicalBilinear_outgoingRemainder_of_causal
    (D : AdaptedInfraredCutoffData) (hcut : (D.shell.dStar : ℝ) ≤ 1) :
    ∃ ε κ c₁ cΓ C Csample Cmoment : ℝ,
      0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧ 0 < Csample ∧ 0 < Cmoment ∧
    ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
    ∀ (j : ℕ) {b ρ : ℝ}, 0 < b → 0 ≤ ρ →
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let L := max 1 (2 * ‖jetAdaptedMomentumInverse D‖)
    ∀ {r : ℕ} (_hr : 0 < r) (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (k : ℕ) (degree : d.external = 2 * k + 2)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (order : Fin 2 ≃ Fin (d.family.words root).length),
    ∀ (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ),
    (∀ i, 0 ≤ N i) →
    CoefficientRgCenteredColorInputs d root pivot κ s b U N →
    let a := d.family
    let n := d.external
    let F := jetKernelOneStepAlternatingContraction a g.value
      (Function.update (sourceRGRawMaskedInput a d.mask U) root
        (sourceRGRawPhysicalBilinearWord d root order U))
    ∃ raw : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ,
      (let n' := 2 * k + 2
       let X := (Fin n' → JetLeg) × (Fin n' → ℤ × ℤ)
       ∀ (localJet : X → ℂ),
         (∀ u, localJet u ≠ 0 → k + jetWordOrder u.1 = 0 ∧ u.2 = 0) →
         let out (u : X) := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) ⟨k, u⟩ *
           ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n' u.1 u.2 - localJet u‖
         Summable out ∧
           (∑' u, out u) ≤ (Cmoment * (s / 2)) *
             (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
             ((r + 1).factorial : ℝ)⁻¹ *
             sourceRGLocalizedDatumBound d s (2 * L + 1 / 2 + Csample / 2 + b ^ 2 / 8)
               c₁ cΓ C b N) ∧
      ∀ {Rφ : ℝ} (φ : JetLowFamily Rφ n), Rφ ≤ Real.pi →
        ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
        (∀ i α, ∀ᵐ k ∂(φ i α).spectralMeasure, k ∈ jetAdaptedLowRegion D j) →
        (((r + 1).factorial : ℂ)⁻¹ *
          (∑ α : Fin n → JetLeg, ∑' x,
            F α x * ∏ i, φ.jetValue i (α i) (x i)) =
          ∑ α : Fin n → JetLeg, ∑' x, raw α x * ∏ i, φ.jetValue i (α i) (x i)) ∧
        ∀ α, Summable (fun x => raw α x * ∏ i, φ.jetValue i (α i) (x i)) := by
  obtain ⟨Csample, κ₀, hCsample, hκ₀, hStep⟩ :=
    sourceRGPhysicalBilinear_outgoingRemainder_of_rows D
  obtain ⟨ε, κ, c₁, cΓ, C, hε, hκ, hCap, hc₁, hcΓ, hC, hShell⟩ :=
    matchedBulkFlow_rescaledCenteredShell_of_causal_of_cap D hκ₀
  obtain ⟨Cmoment, hCmoment, hRemainder⟩ :=
    hStep (κr := 0) (κa := κ) le_rfl (by simpa only [zero_add] using hκ)
  refine ⟨ε, κ, c₁, cΓ, C, Csample, Cmoment, hε, hκ, hc₁, hcΓ, hC, hCsample, hCmoment, ?_⟩
  intro κFlow ρFlow K O hflow hnorm hsmall j b ρ hb hρ s ζ g L r hr d root k degree
    pivot order U N hN hInputs
  obtain ⟨S, hD, hrow⟩ := hShell O hflow hnorm hsmall j
  have hs : s ≤ 1 := (infraredScale_le_dStar D.shell j).trans hcut
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  let R := 2 * ‖jetAdaptedMomentumInverse D‖ * s
  have hR : 0 ≤ R := by
    have hpos := S.scale_pos.le
    unfold R
    positivity
  have hRL : R ≤ L * s :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) S.scale_pos.le
  have hκ' : 0 ≤ 0 + κ := by simpa only [zero_add] using hκ.le
  have hκ_le : 0 + κ ≤ κ := (zero_add κ).le
  let S' := S.shrinkSpatialExponent hκ' hκ_le
  have hD' : S'.HasDisplacementBound R :=
    S.hasDisplacementBound_shrinkSpatialExponent hκ' hκ_le hD
  obtain ⟨raw, hOut, hTest⟩ := hRemainder j hs S' hC.le hb hρ (by simpa only [zero_add] using hCap)
    hR hL hRL hD' hr d root k degree pivot order U N ζ hN
    (by simpa only [zero_add] using hInputs)
    (fun h y v black u => by simpa only [zero_add] using hrow d.family h root pivot y v black u)
  refine ⟨raw, ?_, hTest⟩
  intro n' X localJet hlocal out
  obtain ⟨hsum, hle⟩ := hOut localJet hlocal
  refine ⟨hsum, hle.trans ?_⟩
  have hCount := d.bilinearOutgoingMajorant_le_localizedDatumBound root
    (L := L) (C := C) S.scale_pos.le hcΓ.le hc₁.le hCsample.le hb N hN
  dsimp only at hCount
  let factor := (Cmoment * (s / 2)) *
    (4 * (ρ * Real.sqrt (s / 2)) ^ d.external * ‖ζ⁻¹‖ ^ (d.external / 2)) *
    ((r + 1).factorial : ℝ)⁻¹
  have hf : 0 ≤ factor := by
    have hs := S.scale_pos.le
    dsimp only [factor]
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hCount hf)
  dsimp only [factor]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply le_of_eq
  ring

end TiltedIsing.Impl.RG
