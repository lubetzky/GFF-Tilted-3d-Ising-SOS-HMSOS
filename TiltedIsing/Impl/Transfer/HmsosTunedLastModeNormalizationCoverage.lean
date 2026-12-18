-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeRealized

/-! # Canonical normalization across the full tuned guard -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped Classical

/-- The zero-source boundary comparison in the coordinates of
`HmsosTunedLastModeInputs` (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
@[expose] def HmsosTunedBoundaryProductAt
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup)
    (N : ℕ) (L Cnative cnative : ℝ) (Δ : ℂ) (p : ℝ) : Prop :=
  ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
    ∀ z : Circle × Circle,
      let y := hmsosTunedBoundaryEdgePhases z
      let J := torusFirstStepConvolutionFourierJacobian T y
      let G := freeSectorCharacterGrid T (freeSectorPeriodCharacter T z)
      let V := freeSectorVolume T
      let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
      ‖rgBerezin F β hb ξ hξ T hT w y
          (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0) -
        J⁻¹ * (Complex.exp ((V : ℂ) * Δ) *
          (∏ u ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles u)))‖ ≤
        L * (coefficientRgMovingScale Cnative cnative β + d) * Real.exp (V * p)

/-- Statement — eq. (5.51) [`eq:canonical-normalization-bound`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`].
The compact physical selection chooses the first step and its matched
parameters. The canonical normalization holds at every displayed
dispersion over the compact weight set. At every prepared realization
of that dispersion the same scalar also supplies the boundary-product
bound. The scalar is the realizing sampled scalar there, and is the
pressure-adjusted sampled scalar elsewhere. The constants and threshold
precede the source set. The size cutoff precedes all physical points
and applies to both comparisons. -/
theorem hmsosTunedNormalizationAndPreparedBoundary_of_realizedSampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hRealized : HmsosRealizedSampledPhysicalSelection hexistence hparity)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (C₀ c₀ : ℝ) :
    ∃ (cap extExponent extBound : ℝ)
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
      (MP : CoefficientRgMatchedFlowParameters),
      HmsosRealizedSampledMemberFamily K hK S MP ∧
      ∃ (Δ : ℝ → (ℝ × ℝ) → OpenDensitySimplex →
            LiquidHoneycombWeights → PhysicalDispersionSetup → ℂ)
        (cl Cu L β₀ : ℝ), 0 < cl ∧ 0 < Cu ∧ 0 ≤ L ∧ 0 < β₀ ∧
        ∀ _E : Finset CoefficientRgEdge,
          ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
            ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
              (ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
              (∃ v ∈ W, v.toLiquidHoneycombWeights = w) →
              let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
              let p := hmsosTunedDressedPressure P + (Δ β ξ ρ w P).re
              HmsosTunedBulkNormalizationAt hb hξβ w N cl Cu p ∧
              (HmsosPreparedSampledDispersionAt S MP hb hξ w P →
                HmsosTunedBoundaryProductAt hb hξβ w P N L (max C₀ MP.Cd) (min c₀ MP.cd)
                  (Δ β ξ ρ w P) p) := by
  classical
  obtain ⟨Δn, cln, Cun, βn, hcln, hCun, hβn, hn⟩ :=
    hmsosTunedBulkNormalization_of_realizedSampledPhysicalSelection
      hexistence hparity hRealized K hK W hW
  obtain ⟨cap, extExponent, extBound, S, MP, hMember, hPrepared⟩ :=
    hmsosTunedZeroSourceAtRealizedDispersion_of_realizedSampledPhysicalSelection
      hexistence hparity hRealized K hK W hW C₀ c₀
  obtain ⟨Δs, cls, Cus, L, βs, hcls, hCus, hL, _, hs⟩ := hPrepared
  let Δ (β : ℝ) (ξ : ℝ × ℝ) (ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights)
      (P : PhysicalDispersionSetup) : ℂ :=
    if hb : β ∈ ((FH K hK).slice β).betaRange then
      if hξ : ξ ∈ (FH K hK).parameterRange then
        if HmsosPreparedSampledDispersionAt S MP hb hξ w P then
          Δs β ξ ρ w P
        else Δn β ξ ρ w P
      else Δn β ξ ρ w P
    else Δn β ξ ρ w P
  refine ⟨cap, extExponent, extBound, S, MP, hMember, Δ, min cln cls, max Cun Cus, L,
    max βn βs, lt_min hcln hcls, hCun.trans_le (le_max_left _ _), hL,
    hβn.trans_le (le_max_left _ _), ?_⟩
  intro E β hβ hb
  obtain ⟨Nn, hNn⟩ := hn β ((le_max_left _ _).trans hβ) hb
  obtain ⟨Ns, hNs⟩ := hs E β ((le_max_right _ _).trans hβ) hb
  refine ⟨max Nn Ns, ?_⟩
  intro ξ hξ ρ w P hw hξβ p
  by_cases hP : HmsosPreparedSampledDispersionAt S MP hb hξ w P
  · have hΔ : Δ β ξ ρ w P = Δs β ξ ρ w P := by
      simp only [Δ, dite_eq_left hb, dite_eq_left hξ, ite_eq_left hP]
    obtain ⟨hnorm, hboundary⟩ := hNs ξ hξ ρ w P hP
    refine ⟨?_, fun _ => ?_⟩
    · intro T hT hN
      obtain ⟨hl, hu⟩ := hnorm T hT ((le_max_right _ _).trans hN)
      dsimp only [p]
      rw [hΔ]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right cln cls) (Real.exp_pos _).le).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right (le_max_right Cun Cus) (Real.exp_pos _).le)⟩
    · dsimp only [p]
      rw [hΔ]
      intro T hT hN
      exact hboundary T hT ((le_max_right _ _).trans hN)
  · have hΔ : Δ β ξ ρ w P = Δn β ξ ρ w P := by
      simp only [Δ, dite_eq_left hb, dite_eq_left hξ, ite_eq_right hP]
    refine ⟨?_, fun h => (hP h).elim⟩
    intro T hT hN
    obtain ⟨hl, hu⟩ := hNn ξ hξ ρ w P hw T hT ((le_max_left _ _).trans hN)
    dsimp only [p]
    rw [hΔ]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left cln cls) (Real.exp_pos _).le).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (le_max_left Cun Cus) (Real.exp_pos _).le)⟩

/-- The first conjunct of `HmsosTunedLastModeInputs`, at its full
guard and with the same order for the compact sets, bulk scalar,
temperature threshold and finite-source set. -/
@[expose] def HmsosTunedLastModeNormalizationInputs : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex),
    IsCompact Q → ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ),
      0 < C₀ → 0 < c₀ → 0 < C₁ →
      ∀ (W : Set NormalizedLiquidWeight), IsCompact W →
        ∃ (Δ : ℝ → (ℝ × ℝ) → OpenDensitySimplex →
              LiquidHoneycombWeights → PhysicalDispersionSetup → ℂ)
          (cl Cu L β₀ : ℝ), 0 < cl ∧ 0 < Cu ∧ 0 ≤ L ∧ 0 < β₀ ∧
          ∀ _E : Finset CoefficientRgEdge,
            ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
              ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
                (ρ : OpenDensitySimplex), ρ ∈ Q →
                ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
                  (∃ v ∈ W, v.toLiquidHoneycombWeights = w) →
                  let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
                  let Cnative := max C₀ MP.Cd
                  let cnative := min c₀ MP.cd
                  CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ hξβ
                    MP ρ Cnative cnative C₁ w P →
                  let p := hmsosTunedDressedPressure P + (Δ β ξ ρ w P).re
                  HmsosTunedBulkNormalizationAt hb hξβ w N cl Cu p

/-- Statement — eq. (5.51) [`eq:canonical-normalization-bound`]. The two-sided estimate at the
displayed tuned pressure is available at every guarded output of the
interface, with `Δ, cl, Cu, L, β₀` chosen before `E`. The witness
is the scalar of the prepared boundary comparison whenever that
comparison is available. -/
theorem hmsosTunedLastModeNormalizationInputs_of_realizedSampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hRealized : HmsosRealizedSampledPhysicalSelection hexistence hparity) :
    HmsosTunedLastModeNormalizationInputs := by
  intro K hK Q _ MP C₀ c₀ C₁ _ _ _ W hW
  obtain ⟨_, _, _, _, _, _, Δ, cl, Cu, L, β₀, hcl, hCu, hL, hβ₀, h⟩ :=
    hmsosTunedNormalizationAndPreparedBoundary_of_realizedSampledPhysicalSelection
      hexistence hparity hRealized K hK W hW C₀ c₀
  refine ⟨Δ, cl, Cu, L, β₀, hcl, hCu, hL, hβ₀, fun E β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := h E β hβ hb
  exact ⟨N, fun ξ hξ ρ _ w P hw _ => (hN ξ hξ ρ w P hw).1⟩

end TiltedIsing.Impl.Transfer
