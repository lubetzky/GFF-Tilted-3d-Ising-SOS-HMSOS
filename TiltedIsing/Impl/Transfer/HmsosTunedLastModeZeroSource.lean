-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalizationCoverage
public import TiltedIsing.Impl.Transfer.HmsosTunedCharacterComparison

/-! # The two zero-source clauses of the tuned last-mode input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter

/-- The zero-source clauses of `HmsosTunedLastModeInputs` at the given
compact sets and matched parameters (eq. (5.51) [`eq:canonical-normalization-bound`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`]).
The same scalar, exponent, and size cutoff serve both clauses. -/
@[expose] def HmsosTunedLastModeZeroSourceInputsAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (W : Set NormalizedLiquidWeight) : Prop :=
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
            HmsosTunedBulkNormalizationAt hb hξβ w N cl Cu p ∧
            HmsosTunedBoundaryProductAt hb hξβ w P N L Cnative cnative (Δ β ξ ρ w P) p

/-- Project the input to its zero-source clauses. -/
theorem HmsosTunedLastModeInputs.zeroSourceAt
    (h : HmsosTunedLastModeInputs)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (hQ : IsCompact Q) (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) :
    HmsosTunedLastModeZeroSourceInputsAt K hK Q MP C₀ c₀ C₁ W := by
  obtain ⟨Δ, cl, Cu, L, β₀, hcl, hCu, hL, hβ₀, h⟩ :=
    h K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁ W hW
  refine ⟨Δ, cl, Cu, L, β₀, hcl, hCu, hL, hβ₀, fun E β hβ hb => ?_⟩
  obtain ⟨_, _, _, _, hE⟩ := h E
  obtain ⟨N, hN⟩ := hE β hβ hb
  refine ⟨N, fun ξ hξ ρ hρ w P hw ht => ?_⟩
  obtain ⟨hnorm, hboundary, _⟩ := hN ξ hξ ρ hρ w P hw ht
  exact ⟨hnorm, hboundary⟩

/-- At a fixed `MP`, the physical preflight and a uniform projection of
the tuned guard into its compact class suffice for the two zero-source
clauses. The projection only certifies sampled membership at the
displayed symbol. The normalization and boundary estimates both come
from the stopped readouts of that class. -/
theorem hmsosTunedLastModeZeroSourceInputsAt_of_preflight_and_coverage
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound).val extExponent extBound)
    (hMP : (hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S).Accepts S activity MP)
    (hcover : ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ ((FH K hK).slice β).betaRange)
        (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (ρ : OpenDensitySimplex), ρ ∈ Q →
      ∀
        (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
        (∃ v ∈ W, v.toLiquidHoneycombWeights = w) →
        CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ
          (coefficientRgMemSliceParameterRange (FH K hK) hξ β)
          MP ρ (max C₀ MP.Cd) (min c₀ MP.cd) C₁ w P →
        HmsosPreparedSampledDispersionAt S MP hb hξ w P) :
    HmsosTunedLastModeZeroSourceInputsAt K hK Q MP C₀ c₀ C₁ W := by
  obtain ⟨Δ, cl, Cu, L, β₀, hcl, hCu, hL, hβ₀, hstop⟩ :=
    hmsosTunedZeroSourceBoundsOn_of_preflight hexistence hparity K hK W hW C₀ c₀
      activity extExponent extBound hExtBound S MP hMP
  obtain ⟨b, hcover⟩ := eventually_atTop.mp hcover
  refine ⟨Δ, cl, Cu, L, max β₀ b, hcl, hCu, hL, hβ₀.trans_le (le_max_left _ _), ?_⟩
  intro E β hβ hb
  obtain ⟨N, hN⟩ := hstop E β ((le_max_left _ _).trans hβ) hb
  refine ⟨N, fun ξ hξ ρ hρ w P hw ht => ?_⟩
  exact hN ξ hξ ρ w P (hcover β ((le_max_right _ _).trans hβ) hb ξ hξ ρ hρ w P hw ht)

end TiltedIsing.Impl.Transfer
