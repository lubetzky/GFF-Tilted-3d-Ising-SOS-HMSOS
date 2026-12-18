-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightInitialEndpoint
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightQuadraticUniform
import Mathlib.Tactic

/-! # The physical complex beta estimate from the reference slope -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped ENNReal

/-- On the physical equal-weight chart, the initial trim estimate and
the pure-reference scalar slope identity suffice for the complex beta
bound (Proposition 5.21 [`prop:conditional-beta-comparison`]). The calculus constants, cutoff
ceiling, history radius and estimate constant are chosen before the
chart point, initial kernel, history and scale. The quadratic-history
comparison uses the outgoing outer-chart carry. The final estimate
is beta units. -/
theorem hmsosEqualWeight_nonreferenceBeta_decay_of_trimBound_and_referenceSlope
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights))
    (κmax : {u : ℝ // 0 < u} := ⟨1, one_pos⟩) :
    ∃ (K : JetFlowConstants) (S r C : ℝ), 0 < S ∧ 0 < r ∧ 0 < C ∧ K.κ ≤ κmax.val ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler K ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalComplexHistory) (e δ : ℝ),
            0 ≤ e → e ≤ r → 0 ≤ δ → δ ≤ K.ε₀ → H.InDomain e →
            (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
              K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) →
            CoefficientRgComplexReferenceSlopeAt D H →
            ∀ j, ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
              C * (δ + e ^ 2 + e * A.s.val) * criticalHistoryDecay ^ j := by
  obtain ⟨Sq, rq, B, hSq, hrq, _, hquad⟩ := hmsosEqualWeight_quadraticEndpoint_le_of_witness W
  obtain ⟨K, S, r, C, hS, hr, hC, hκ, hcalculus, hbeta⟩ :=
    hmsosEqualWeight_nonreferenceBeta_decay_of_trimBound_and_residualBounds W B κmax
  refine ⟨K, min Sq S, min rq r, C, lt_min hSq hS, lt_min hrq hr, hC, hκ, hcalculus, ?_⟩
  intro c A hW hb hs y D P hscale hsymbol hmap hchi V H e δ he her hδ hδK hH hV hSlope
  refine hbeta A hW hb (hs.trans (min_le_right _ _)) y D hscale hsymbol hmap hchi
    V H e δ he (her.trans (min_le_right _ _)) hδ hδK hH hV ⟨.of_referenceSlope hSlope, ?_⟩
  intro j
  have h := (hquad A hW hb (hs.trans (min_le_left _ _)) y D hscale hsymbol hmap hchi).2
    H e he (her.trans (min_le_left _ _)) hH j
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he) ?_)
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _) (norm_nonneg _)

end TiltedIsing.Impl.RG
