-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound

/-! # Physical source estimates at a sampled bulk member -/

public section

namespace TiltedIsing.Impl.RG

/-- The joint source bounds on the production output of the selected
sampled flow. Supply the first-step kernel of that member and fix the
source norm parameters, five real constants and support-radius function
before temperature, slope and weight. The source norm has its own spatial
and fermion-degree weights (Lemma 5.30 [`lem:source-endpoints-localization`]). The Taylor component is
the consumer form of the pruned-tree estimate on each finite support,
including the merger-scale bound. The one-source component supplies
the blocks for the causal recursion in the unit direction at each
physical edge (Proposition 5.31 [`prop:source-flow-bound`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] def CoefficientRgSampledBulkSourceBoundsAt
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (κSource ρSource C c : ℝ) (r₀ : Finset CoefficientRgEdge → ℝ)
    (Kflow Cflow rflow : ℝ) : Prop :=
  CoefficientRgSourceShellPhysicalTaylorOn D O.normalizedShells O.prescribedHistory
    O.initialInteraction kernel C c r₀ ∧
    ∀ e : CoefficientRgEdge, ∃ blocks state free,
      CoefficientRgPhysicalSourceFlowInputsAt D O
        (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
        (fun _ => 1) κSource ρSource Kflow Cflow rflow blocks state free

end TiltedIsing.Impl.RG

end
