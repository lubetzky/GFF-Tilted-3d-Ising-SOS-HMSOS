-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCausalDisplacement
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction

/-! # Residual displacement on the matched physical source pairing -/

public section

namespace TiltedIsing.Impl.RG

/-- A matched bulk member uses the displaced Gram vectors of its actual
normalized shell. The threshold is fixed before the member and scale;
the ratio constant is the one from the matched member's uniform bounds
(Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_treeControlWithDisplacement_of_causal
    (D : AdaptedInfraredCutoffData) :
    ∃ ε κ c₁ cΓ : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ {κFlow ρ C : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρ),
        O.FlowIsCausal → O.HasCausalNormalization C → C * O.dBeta ^ 2 ≤ ε →
        ∀ j, ∃ S : JetKernelTreeShellControl (sourceRGPairing D O.normalizedShells j) κ
            (infraredScale D.shell j) c₁ cΓ,
          S.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) := by
  obtain ⟨ε, κ, c₁, cΓ, hε, hκ, hc₁, hcΓ, htree⟩ :=
    criticalCausalShells_treeControlWithDisplacement_of_small_history D
  refine ⟨ε, κ, c₁, cΓ, hε, hκ, hc₁, hcΓ, ?_⟩
  intro κFlow ρ C O hflow hnorm hsmall j
  let Dh := criticalHalfCutoff D
  let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
  have hscalar : ∀ k, |R.z k| ≤ ε := by
    intro k
    cases k with
    | zero => rw [R.z_zero, abs_zero]; exact hε.le
    | succ k =>
      have hratio : O.referenceNormalization (k + 1) / O.referenceNormalization k - 1 =
          R.z (k + 1) := hnorm.ratio_eq_scalarJet k
      rw [← hratio]
      exact (hnorm.2.2 k).trans hsmall
  obtain ⟨_, _, _, _, _, hhistory, _, _, hshell, _, _⟩ := hflow
  have hb := htree R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2)
    false j (fun k _ => hscalar k) j le_rfl
  have hshell' : O.normalizedShells =
      criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false := by
    dsimp only [R]
    rw [hhistory]
    exact hshell
  rw [hshell']
  exact hb

end TiltedIsing.Impl.RG
