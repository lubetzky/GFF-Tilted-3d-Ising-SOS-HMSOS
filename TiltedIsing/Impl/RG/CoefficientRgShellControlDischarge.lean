-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
public import TiltedIsing.Impl.RG.CoefficientRgStatementsFlowOutputs

/-!
# The shell clause of the first-integration hypothesis discharge

the proof of Theorem 5.1 [`thm:coefficient-rg`] (§5.8 [`sec:rg-proof-completion`]) asserts that the small
first-step kernels satisfy the hypotheses of
`thm:conditional-renormalized-trees` and
`thm:critical-flow-fixed-dispersion`. Among the tree hypotheses
(Theorem 5.17 [`thm:conditional-renormalized-trees`]), the uniform shell bounds for the normalized propagators
are discharged here for the actual shells of the critical flow, in the
outer chart in which they are integrated (`criticalCausalShells_eq_outer`,
`criticalCausalIntegratedKernel_eq_outer`). The remaining premises are the
first-step and flow outputs: the identified bulk kernel and its endpoint
norm, and the smallness of the local coefficients and normalization ratios.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- **First-integration discharge with the shell clause proved**
(§5.8 [`sec:rg-proof-completion`] with Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]). There are tree-shell
constants `κ, c₁, cΓ` and a threshold `ε₁`, depending only on the outer
chart, such that `FirstIntegrationHypothesisDischargeStatement` holds for
the actual shells of the critical flow, in the outer chart, whenever
the history and the first-step kernel satisfy the remaining (numerical)
conjuncts. Conditional helper: the premises are the first-step and flow
outputs, not source hypotheses. -/
theorem firstIntegrationHypothesisDischarge_of_criticalFlowHistory
    [LinearOrder FieldOccurrence] (outer : AdaptedInfraredCutoffData) :
    ∃ (ε₁ : ℝ) (κ c₁ cΓ : {x : ℝ // 0 < x}), 0 < ε₁ ∧
      ∀ (εtree : ConditionalRGDegreeParameter), εtree.val ≤ ε₁ →
      ∀ (εcrit δ ρ : ℝ) (j : ℕ) (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ (H : JetKernelPrescribedHistory) (W : ConditionalRGOrderedKernelFamily)
        (Kbulk : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
        (Hcrit : SourceCriticalHistory),
        (∀ k, H.normalization k = 1 + (z (k + 1) : ℂ)) →
        (∀ k ≤ j, ‖jetFlowLocalEncode (H.localCoefficients k)‖ ≤ εtree.val) →
        (∀ k ≤ j, |z (k + 1)| ≤ εtree.val) →
        W = coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p →
        0 < εcrit → 0 < ρ → ρ ≤ εcrit → 0 ≤ δ → δ ≤ εtree.val → δ ≤ εcrit ^ 2 →
        conditionalRGInfraredEndpointNorm εtree outer.shell.dStar κ
          (coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p) ≤ ENNReal.ofReal δ →
        SourceCriticalHistorySmall Hcrit εcrit ρ →
        FirstIntegrationHypothesisDischargeStatement outer κ c₁ cΓ εtree εcrit δ ρ j
          (criticalCausalShells (criticalHalfCutoff outer)
            (criticalMatchingShell (criticalHalfCutoff outer) (adaptedInfraredCutoff outer 0)
              false) z Z false) H W Kbulk p Hcrit := by
  obtain ⟨ε₁, κ, c₁, cΓ, hε₁, hκ, hc₁, hcΓ, hhist⟩ :=
    criticalCausalShells_sourceRGHistoryBounds outer
  refine ⟨ε₁, ⟨κ, hκ⟩, ⟨c₁, hc₁⟩, ⟨cΓ, hcΓ⟩, hε₁, ?_⟩
  intro εtree hεtree εcrit δ ρ j z Z hz0 hZ0 hstep H W Kbulk p Hcrit hnorm hloc hz hW
    hεcrit hρ hρcrit hδ hδtree hδcrit hbulk hcrit
  exact firstIntegrationHypothesisDischarge_of_components outer ⟨κ, hκ⟩ ⟨c₁, hc₁⟩ ⟨cΓ, hcΓ⟩
    εtree εcrit δ ρ j _ H W Kbulk p Hcrit hW hεcrit hρ hρcrit hδ hδtree hδcrit hbulk
    (hhist εtree.val hεtree z Z hz0 hZ0 hstep false H j hnorm hloc hz) hcrit

/-! ### Every smaller line exponent -/

/-- `criticalRunningShell_sourceRGShellBounds` at every line exponent
`κ ≤ κ₀`, the shell constants chosen after `κ`. -/
theorem criticalRunningShell_sourceRGShellBounds_le (D : AdaptedInfraredCutoffData) :
    ∃ ε₀ t₀ κ₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < κ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ c₁ cΓ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (j : ℕ) (z Z : ℝ) (reference : Bool), |z| ≤ ε₀ →
        (reference = true ∨ |Z - 1| ≤ ε₀ ∨ (0 < Z ∧ infraredScale D.shell j ≤ t₀ * Z)) →
        SourceRGShellBounds D j κ c₁ cΓ (fun w => jetWickAdaptedRunningMultiplier D j w
          (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Z : ℂ)
          (1 + (z : ℂ)) reference) := by
  obtain ⟨ε₀, t₀, A, B, hε₀, hε₀h, ht₀, hA, hB, hjets⟩ := criticalRescaledRunningShell_jets D
  obtain ⟨κ₀, hκ₀, hle⟩ := sourceRGShellBounds_of_rescaledJets_le D A B hA hB
  refine ⟨ε₀, t₀, κ₀, hε₀, hε₀h, ht₀, hκ₀, ?_⟩
  intro κ hκ hκκ
  obtain ⟨c₁, cΓ, hc₁, hcΓ, hbounds⟩ := hle κ hκ hκκ
  refine ⟨c₁, cΓ, hc₁, hcΓ, ?_⟩
  intro j z Z reference hz hregime
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hreg : CriticalRunningRegime D j ε₀ t₀ (criticalRunningShellParameter D j Z reference) := by
    cases reference
    · simp only [criticalRunningShellParameter, Bool.false_eq_true, ite_false]
      rcases hregime with h | h | ⟨hZ, hsZ⟩
      · exact absurd h (by simp)
      · exact Or.inr ⟨Z, h, rfl⟩
      · exact Or.inl ⟨div_nonneg hs.le hZ.le, (div_le_iff₀ hZ).mpr (by linarith)⟩
    · simp only [criticalRunningShellParameter, ite_true]
      exact Or.inl ⟨le_rfl, ht₀.le⟩
  apply hbounds j
  · intro w
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    exact contDiff_const.mul ((hjets j w z _ hz hreg).1.comp (contDiff_id.const_smul _))
  · intro w
    exact jetWickAdaptedRunningMultiplier_support D j w _ _ _ reference
  · intro w q a b
    have heq : shellRescaledMultiplier (jetWickAdaptedRunningMultiplier D j w
        (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Z : ℂ)
        (1 + (z : ℂ)) reference) (infraredScale D.shell j) =
        criticalRescaledRunningShell D j w z (criticalRunningShellParameter D j Z reference) := by
      funext u
      exact jetWickAdaptedRunningMultiplier_rescaled D j w z Z reference u
    rw [heq]
    exact (hjets j w z _ hz hreg).2 q a b

/-- The tree history bounds for the actual shells (outer chart) at every
line exponent `κ ≤ κ₀`. -/
theorem criticalCausalShells_sourceRGHistoryBounds_le (outer : AdaptedInfraredCutoffData) :
    ∃ ε₁ κ₀ : ℝ, 0 < ε₁ ∧ 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ c₁ cΓ : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ ∀ ε : ℝ, ε ≤ ε₁ →
      ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 → (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ (reference : Bool) (H : JetKernelPrescribedHistory) (j : ℕ),
        (∀ k, H.normalization k = 1 + (z (k + 1) : ℂ)) →
        (∀ k ≤ j, ‖jetFlowLocalEncode (H.localCoefficients k)‖ ≤ ε) →
        (∀ k ≤ j, |z (k + 1)| ≤ ε) →
        SourceRGHistoryBounds outer κ c₁ cΓ ε j
          (criticalCausalShells (criticalHalfCutoff outer)
            (criticalMatchingShell (criticalHalfCutoff outer) (adaptedInfraredCutoff outer 0)
              reference) z Z reference) H := by
  obtain ⟨ε₀, t₀, κ₀, hε₀, -, ht₀, hκ₀, hshell⟩ := criticalRunningShell_sourceRGShellBounds_le outer
  obtain ⟨ε₂, hε₂, -, hhist⟩ := criticalNormalization_regime outer.shell.dStar.property ht₀ hε₀
  refine ⟨min ε₂ ε₀, κ₀, lt_min hε₂ hε₀, hκ₀, ?_⟩
  intro κ hκ hκκ
  obtain ⟨c₁, cΓ, hc₁, hcΓ, hb⟩ := hshell κ hκ hκκ
  refine ⟨c₁, cΓ, hc₁, hcΓ, ?_⟩
  intro ε hε z Z hz0 hZ0 hstep reference H j hnorm hloc hz k hk
  have hzall : ∀ i ≤ j, |z i| ≤ min ε₂ ε₀ := by
    intro i hi
    cases i with
    | zero => rw [hz0, abs_zero]; exact (lt_min hε₂ hε₀).le
    | succ i => exact (hz i (by omega)).trans hε
  refine ⟨hloc k hk, ?_, ?_⟩
  · rw [hnorm k, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact hz k hk
  · rw [criticalCausalShells_eq_outer outer z Z hz0 hZ0 reference k]
    apply hb k (z k) (Z (k - 1)) reference ((hzall k hk).trans (min_le_right _ _))
    cases k with
    | zero => exact Or.inr (Or.inl (by simp [hZ0, hε₀.le]))
    | succ k =>
      obtain ⟨hpos, hreg⟩ := hhist z Z hZ0 hstep k
        (fun i hi => (hzall i (by omega)).trans (min_le_left _ _))
      simp only [Nat.add_sub_cancel]
      rcases hreg with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hpos, by simpa [infraredScale] using h⟩)

/-- The first-integration discharge (outer chart) with the shell clause
proved, at every line exponent `κ ≤ κ₀`, so that `κ` can be matched to the
endpoint-norm margin before the shell constants are chosen. -/
theorem firstIntegrationHypothesisDischarge_of_criticalFlowHistory_le
    [LinearOrder FieldOccurrence] (outer : AdaptedInfraredCutoffData) :
    ∃ ε₁ κ₀ : ℝ, 0 < ε₁ ∧ 0 < κ₀ ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ κ₀ →
      ∃ c₁ cΓ : {x : ℝ // 0 < x},
      ∀ (εtree : ConditionalRGDegreeParameter), εtree.val ≤ ε₁ →
      ∀ (εcrit δ ρ : ℝ) (j : ℕ) (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ (H : JetKernelPrescribedHistory) (W : ConditionalRGOrderedKernelFamily)
        (Kbulk : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
        (Hcrit : SourceCriticalHistory),
        (∀ k, H.normalization k = 1 + (z (k + 1) : ℂ)) →
        (∀ k ≤ j, ‖jetFlowLocalEncode (H.localCoefficients k)‖ ≤ εtree.val) →
        (∀ k ≤ j, |z (k + 1)| ≤ εtree.val) →
        W = coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p →
        0 < εcrit → 0 < ρ → ρ ≤ εcrit → 0 ≤ δ → δ ≤ εtree.val → δ ≤ εcrit ^ 2 →
        conditionalRGInfraredEndpointNorm εtree outer.shell.dStar κ
          (coefficientRgTorusFirstStepOrderedBulkKernel Kbulk p) ≤ ENNReal.ofReal δ →
        SourceCriticalHistorySmall Hcrit εcrit ρ →
        FirstIntegrationHypothesisDischargeStatement outer κ c₁ cΓ εtree εcrit δ ρ j
          (criticalCausalShells (criticalHalfCutoff outer)
            (criticalMatchingShell (criticalHalfCutoff outer) (adaptedInfraredCutoff outer 0)
              false) z Z false) H W Kbulk p Hcrit := by
  obtain ⟨ε₁, κ₀, hε₁, hκ₀, hhist⟩ := criticalCausalShells_sourceRGHistoryBounds_le outer
  refine ⟨ε₁, κ₀, hε₁, hκ₀, ?_⟩
  intro κ hκκ
  obtain ⟨c₁, cΓ, hc₁, hcΓ, hb⟩ := hhist κ.val κ.property hκκ
  refine ⟨⟨c₁, hc₁⟩, ⟨cΓ, hcΓ⟩, ?_⟩
  intro εtree hεtree εcrit δ ρ j z Z hz0 hZ0 hstep H W Kbulk p Hcrit hnorm hloc hz hW
    hεcrit hρ hρcrit hδ hδtree hδcrit hbulk hcrit
  exact firstIntegrationHypothesisDischarge_of_components outer κ ⟨c₁, hc₁⟩ ⟨cΓ, hcΓ⟩
    εtree εcrit δ ρ j _ H W Kbulk p Hcrit hW hεcrit hρ hρcrit hδ hδtree hδcrit hbulk
    (hb εtree.val hεtree z Z hz0 hZ0 hstep false H j hnorm hloc hz) hcrit

end TiltedIsing.Impl.RG

/-!
## `firstIntegrationHypothesisDischarge_of_criticalFlowHistory`

Verbatim statement: see the declaration above (it is long; the binders are,
in order) — the outer chart; `∃ ε₁ κ c₁ cΓ` (depending only on the chart);
`∀ εtree ≤ ε₁`; `∀ εcrit δ ρ j`; `∀ z Z` with `z 0 = 0`, `Z 0 = 1` and the
recursion; `∀ H W Kbulk p Hcrit`; premises: normalization field `1 + z(k+1)`,
local coefficients `≤ εtree` and `|z(k+1)| ≤ εtree` for `k ≤ j`, the bulk
identification `W = …OrderedBulkKernel Kbulk p`, the numerical relations
`0 < εcrit`, `0 < ρ ≤ εcrit`, `0 ≤ δ ≤ εtree`, `δ ≤ εcrit²`, the endpoint norm
bound at `outer.shell.dStar`, and `SourceCriticalHistorySmall Hcrit εcrit ρ`;
conclusion: `FirstIntegrationHypothesisDischargeStatement outer κ c₁ cΓ εtree
εcrit δ ρ j (criticalCausalShells (criticalHalfCutoff outer) (criticalMatchingShell
… false) z Z false) H W Kbulk p Hcrit`.

* Source: the proof of Theorem 5.1 [`thm:coefficient-rg`], §5.8 [`sec:rg-proof-completion`]; tree
 hypotheses Theorem 5.17 [`thm:conditional-renormalized-trees`]; shells §5.4.2 [`sec:critical-flow`].
* What is proved: the `SourceRGHistoryBounds` conjunct's shell clause, for
 the actual flow shells, with constants independent of the history and of
 `εtree ≤ ε₁` (`criticalCausalShells_sourceRGHistoryBounds`).
* What remains premises (conditional helper): the first-step numerical
 conjuncts and the flow's local-coefficient and ratio smallness.
-/
