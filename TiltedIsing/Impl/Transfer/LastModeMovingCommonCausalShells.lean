-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonRunningJets
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonShellJets
import Mathlib.Tactic

/-! # Planar shell constants for the matched physical family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ContDiff

/-- All planar shells in the matched family have the same Gram and
line bounds once the normalization ratios are inside a common interval.
The shell at index zero is the bare matching annulus and later shells
use the physically absorbed multiplier (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_uniformMatchedCausalShellBounds_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ I ε κ c₁ cΓ : ℝ, 1 ≤ I ∧ 0 < ε ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      let D := M.infrared
      let Z := M.bulk.referenceNormalization
      let z j := if j = 0 then 0 else Z j / Z (j - 1) - 1
      let g := criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false
      ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
      ∀ j, (∀ i < j, |Z (i + 1) / Z i - 1| ≤ ε) → SourceRGShellBounds D j κ c₁ cΓ (g j) := by
  let I₀ := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  have hI₀ : 0 < I₀ :=
    mul_pos (by norm_num) (inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall))
  let e := Complex.equivRealProdCLM
  let I := 1 + I₀ + ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖
  have hI : 1 ≤ I := by
    dsimp [I]
    linarith only [hI₀, show 0 ≤ ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖ by
      positivity]
  obtain ⟨ε₀, t₀, A, B, hε₀, _, ht₀, hA, hB, hjet⟩ := lastMode_uniformMatchedRunningShell_jets F
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hshell⟩ :=
    lastMode_sourceShellBounds_of_commonJets I F.s₀.1 A B hI F.s₀.property hA hB
  obtain ⟨ε₁, hε₁, _, hhist⟩ := criticalNormalization_regime F.s₀.property ht₀ hε₀
  refine ⟨I, min ε₁ ε₀, κ, c₁, cΓ, hI, lt_min hε₁ hε₀, hκ, hc₁, hcΓ, ?_⟩
  intro a β δ w Dk M hP hχ D Z z g
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I₀ := by
    change ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ I₀
    rw [lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
  have hInv' : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := by
    refine hInv.trans ?_
    dsimp only [I]
    linarith only [show 0 ≤ ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖ by
      positivity]
  have hJetInv : ‖jetAdaptedMomentumInverse D‖ ≤ I := by
    unfold jetAdaptedMomentumInverse
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    change ‖e.symm.toContinuousLinearMap‖ *
      ‖D.A.symm.toContinuousLinearMap.comp e.toContinuousLinearMap‖ ≤ I
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hInv (norm_nonneg e.toContinuousLinearMap))
      (norm_nonneg e.symm.toContinuousLinearMap)
    dsimp only [I]
    linarith only [h, hI₀]
  have hstar : D.shell.dStar.1 = F.s₀.1 := by
    have h := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hP)
    change infraredScale M.infrared.shell 0 = F.s₀.1 at h
    simpa only [infraredScale, pow_zero, div_one] using h
  have hZ₀ : Z 0 = 1 := by
    change M.bulk.referenceNormalization 0 = 1
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  have hrec (k : ℕ) : Z (k + 1) = Z k * (1 + z (k + 1)) := by
    simp only [z, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [show 1 + (Z (k + 1) / Z k - 1) = Z (k + 1) / Z k by ring]
    exact (mul_div_cancel₀ _ (M.bulk.referenceNormalization_pos k).ne').symm
  refine ⟨hJetInv, ?_⟩
  intro j ratios
  have hz (k : ℕ) (hk : k ≤ j) : |z k| ≤ min ε₁ ε₀ := by
    cases k with
    | zero => simpa [z] using (lt_min hε₁ hε₀).le
    | succ k => simpa [z] using ratios k (Nat.lt_of_succ_le hk)
  let Zprev := Z (j - 1)
  let μ := criticalRunningShellParameter D j Zprev false
  have hreg : CriticalRunningRegime D j ε₀ t₀ μ := by
    cases j with
    | zero =>
      exact Or.inr ⟨Z 0, by rw [hZ₀, sub_self, abs_zero]; exact hε₀.le, rfl⟩
    | succ k =>
      obtain ⟨hpos, hreg⟩ := hhist z Z hZ₀ hrec k
        (fun i hi => (hz i (hi.trans (Nat.le_succ _))).trans (min_le_left _ _))
      rcases hreg with hclose | hsmall
      · exact Or.inr ⟨Z k, hclose, rfl⟩
      · apply Or.inl
        change 0 ≤ infraredScale D.shell (k + 1) / Z k ∧
          infraredScale D.shell (k + 1) / Z k ≤ t₀
        exact ⟨div_nonneg (div_pos D.shell.dStar.property (by positivity)).le hpos.le,
          (div_le_iff₀ hpos).mpr (by simpa only [infraredScale, hstar] using hsmall)⟩
  change SourceRGShellBounds D j κ c₁ cΓ
    (criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) z Z false j)
  rw [criticalCausalShells_eq_outer D z Z (ite_eq_left rfl) hZ₀ false j]
  have hjets (ν : Fin 2) := hjet a M hP hχ j ν (z j) μ ((hz j le_rfl).trans (min_le_right _ _)) hreg
  apply hshell D hInv' hJetInv hstar.le j
  · intro ν
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    exact contDiff_const.mul ((hjets ν).1.comp (contDiff_id.const_smul _))
  · intro ν
    exact jetWickAdaptedRunningMultiplier_support D j ν _ _ _ false
  · intro ν u m n
    have heq : shellRescaledMultiplier (jetWickAdaptedRunningMultiplier D j ν
        (fun q => 1 + (z j : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) (Zprev : ℂ)
        (1 + (z j : ℂ)) false) (infraredScale D.shell j) =
        criticalRescaledRunningShell D j ν (z j) μ := by
      funext u
      exact jetWickAdaptedRunningMultiplier_rescaled D j ν (z j) Zprev false u
    change ‖shellMultiPartial _ (m, n) u‖ ≤ _
    rw [heq]
    exact (hjets ν).2 u m n

end TiltedIsing.Impl.Transfer
