-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePairingDisplacement
public import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Displacement of the physical normalized running shell -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- The actual running shells have common Gevrey bounds through every
finite small normalization history (Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]). -/
theorem criticalCausalShells_rescaledJets_of_small_history (D : AdaptedInfraredCutoffData) :
    ∃ ε A B : ℝ, 0 < ε ∧ 0 < A ∧ 0 < B ∧
      ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
        ∀ (reference : Bool) (j : ℕ), (∀ k ≤ j, |z k| ≤ ε) →
        ∀ k ≤ j, ∀ w : Fin 2,
          let G := criticalCausalShells (criticalHalfCutoff D)
            (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference)
            z Z reference k w
          ContDiff ℝ ∞ G ∧ Function.support G ⊆ adaptedInfraredMomentumAnnulus D k ∧
            ShellRescaledGevreyJets G (infraredScale D.shell k) A B := by
  obtain ⟨ε₀, t₀, A, B, hε₀, -, ht₀, hA, hB, hjets⟩ := criticalRescaledRunningShell_jets D
  obtain ⟨ε₁, hε₁, -, hhist⟩ :=
    criticalNormalization_regime D.shell.dStar.property ht₀ hε₀
  refine ⟨min ε₁ ε₀, A, B, lt_min hε₁ hε₀, hA, hB, ?_⟩
  intro z Z hz0 hZ0 hstep reference j hz k hk w
  let s := infraredScale D.shell k
  have hsmall := (hz k hk).trans (min_le_right _ _)
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hZ : |Z (k - 1) - 1| ≤ ε₀ ∨ (0 < Z (k - 1) ∧ s ≤ t₀ * Z (k - 1)) := by
    cases k with
    | zero => exact Or.inl (by simp [hZ0, hε₀.le])
    | succ k =>
      obtain ⟨hpos, hreg⟩ := hhist z Z hZ0 hstep k
        (fun i hi => (hz i (by omega)).trans (min_le_left _ _))
      simp only [Nat.add_sub_cancel]
      rcases hreg with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hpos, by simpa [s, infraredScale] using h⟩
  have hreg : CriticalRunningRegime D k ε₀ t₀
      (criticalRunningShellParameter D k (Z (k - 1)) reference) := by
    cases reference
    · simp only [criticalRunningShellParameter, Bool.false_eq_true, ite_false]
      rcases hZ with h | ⟨hpos, hscale⟩
      · exact Or.inr ⟨_, h, rfl⟩
      · exact Or.inl ⟨div_nonneg hs.le hpos.le, (div_le_iff₀ hpos).mpr hscale⟩
    · exact Or.inl (by simp [criticalRunningShellParameter, ht₀.le])
  let G (w : Fin 2) := jetWickAdaptedRunningMultiplier D k w
    (fun q => 1 + (z k : ℂ) * (adaptedInfraredCutoff D k q : ℂ)) (Z (k - 1) : ℂ)
    (1 + (z k : ℂ)) reference
  have hj := hjets k w (z k) _ hsmall hreg
  have hsmooth : ContDiff ℝ ∞ (G w) := by
    dsimp [G]
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    exact contDiff_const.mul (hj.1.comp (contDiff_id.const_smul _))
  have hsupp : Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D k :=
    jetWickAdaptedRunningMultiplier_support D k w _ _ _ reference
  have hjet : ShellRescaledGevreyJets (G w) s A B := by
    intro q a b
    have heq : shellRescaledMultiplier (G w) s =
        criticalRescaledRunningShell D k w (z k)
          (criticalRunningShellParameter D k (Z (k - 1)) reference) := by
      funext q
      exact jetWickAdaptedRunningMultiplier_rescaled D k w _ _ reference q
    rw [heq]
    exact hj.2 q a b
  dsimp only
  rw [criticalCausalShells_eq_outer D z Z hz0 hZ0 reference k]
  exact ⟨hsmooth, hsupp, hjet⟩

/-- On the causal normalized shells, the weighted line difference keeps
one extra power of scale. All bounds use the actual running multiplier.
The scalar history is small through the last integration under study
(§5.4.2 [`sec:critical-flow`]; Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem criticalCausalShells_weightedDifference_of_small_history (D : AdaptedInfraredCutoffData) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
      ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
        ∀ (reference : Bool) (j : ℕ), (∀ k ≤ j, |z k| ≤ ε) →
        ∀ k ≤ j, ∀ (w : Fin 2) (m n : JetMultiIndex) (u : ℤ × ℤ),
          let shells := criticalCausalShells (criticalHalfCutoff D)
            (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference)
            z Z reference
          let s := infraredScale D.shell k
          let J := jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (shells k v)) m n w
          let h (x : ℤ × ℤ) := J (x + u) - J x
          Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (s * momentumNorm (x.1, x.2))) * ‖h x‖) ∧
          infraredWeightedL1 s c h ≤ C * s ^ (m.order + n.order) * ‖jetShellSite u‖ *
            Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨ε, A, B, hε, hA, hB, hjets⟩ := criticalCausalShells_rescaledJets_of_small_history D
  obtain ⟨C, c, hC, hc, hdecay⟩ :=
    jetShellMultiplierJets_weightedDifference_of_rescaledJets D A B hA hB
  refine ⟨ε, C, c, hε, hC, hc, ?_⟩
  intro z Z hz0 hZ0 hstep reference j hz k hk w m n u
  have h := hjets z Z hz0 hZ0 hstep reference j hz k hk w
  exact hdecay k _ w h.1 h.2.1 h.2.2 m n u

/-- The actual running shells admit residual Gram vectors with the
annular displacement gain, uniformly through each finite small normalization
history (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem criticalCausalShells_treeControlWithDisplacement_of_small_history
    (D : AdaptedInfraredCutoffData) :
    ∃ ε κ c₁ cΓ : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
        ∀ (reference : Bool) (j : ℕ), (∀ k ≤ j, |z k| ≤ ε) →
        ∀ k ≤ j,
          let G := criticalCausalShells (criticalHalfCutoff D)
            (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference)
            z Z reference k
          ∃ S : JetKernelTreeShellControl (sourceRGShellPairing D G) κ
              (infraredScale D.shell k) c₁ cΓ,
            S.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell k) := by
  obtain ⟨ε, A, B, hε, hA, hB, hjets⟩ := criticalCausalShells_rescaledJets_of_small_history D
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, htree⟩ :=
    sourceRGShellPairing_treeControlWithDisplacement_of_rescaledJets D A B hA hB
  refine ⟨ε, κ, c₁, cΓ, hε, hκ, hc₁, hcΓ, ?_⟩
  intro z Z hz0 hZ0 hstep reference j hz k hk
  have h := hjets z Z hz0 hZ0 hstep reference j hz k hk
  exact htree k _ (fun w => (h w).1) (fun w => (h w).2.1) (fun w => (h w).2.2)

end TiltedIsing.Impl.RG
