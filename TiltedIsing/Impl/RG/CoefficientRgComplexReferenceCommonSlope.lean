-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
import all TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
import Mathlib.Tactic

/-! # The common kinetic readout on small complex reference histories -/

public section

namespace TiltedIsing.Impl.RG

/-- The outgoing slope on the small complex history ball is the
common scalar picked by the actual recursion. Inversion gives the
mass row of the same output (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferenceReadout_uniform_of_shellBounds
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ r > 0, ∀ (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory) (e : ℝ),
      0 ≤ e → e ≤ r → m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ k, ‖H.lambda k‖ ≤ e) →
      (∀ (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
        SourceRGShellBounds D k C.κ C.c₁ C.cΓ (criticalComplexShells D z true k)) →
      CoefficientRgComplexReferenceReadoutAt D H := by
  obtain ⟨rR, _, hrR, _, hR⟩ :=
    coefficientRgReferenceScalarHistory_le_of_shellControl C bounds hm
      (by norm_num : (0 : ℝ) < 1 / 96) le_rfl
  obtain ⟨κ, ρ, r, hκ, hρ, hr, hP⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases C.κ_pos C.c₁_pos C.cΓ_pos
  refine ⟨min rR r, lt_min hrR hr, ?_⟩
  intro D H e he her hlin hl hS
  let z := criticalComplexScalarHistory D H.lambda
  have hz (k : ℕ) : ‖z k‖ ≤ 1 / 96 :=
    (hR D H.lambda e he (her.trans (min_le_left _ _)) hlin hl
      (fun u hu k => (hS (fun _ => u) k hu).1.2) k).2.le
  apply CoefficientRgComplexReferenceReadoutAt.of_referenceSlope
  intro j w i
  let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory H.lambda)
    (JetKernel.zero D.shell.p) z true j
  obtain ⟨hf, hrot, hreflect⟩ := hP D H.lambda z j e he (her.trans (min_le_right _ _))
    (fun k _ => hl k) (fun k _ => hz k) (fun k _ => hS z k (hz k))
  obtain ⟨c, hc⟩ := hf.referenceCommonSlope_of_symbolPhases hκ hρ hrot hreflect
  have hc' : z (j + 1) = c := by
    have he := criticalComplexScalarHistory_step D H.lambda j
    change z (j + 1) = (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
      linearDispersion D.shell 0 (jetMomentumBasis 0) at he
    rw [he, hc, mul_div_cancel_right₀ _ (complexReferenceSlope_linear_ne_zero D)]
  dsimp only
  rw [complexReferenceSlope_normalize, hc, ← hc']

end TiltedIsing.Impl.RG
