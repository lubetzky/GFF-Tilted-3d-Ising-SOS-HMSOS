-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatInteriorKernel
public import TiltedIsing.Impl.RG.FirstBalanceCosts
import Mathlib.Tactic

/-! # Weighted costs of a fat patch in its torus chart gauge

The black kernel is the image sum of the whole selected column. Taking
the image sum after forming the column preserves the interior
cancellation (Step 1 of the proof of Proposition 5.12 [`st:first-external`]; Step 2 of the proof of Proposition 5.12 [`st:first-balance`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
namespace TiltedIsing.Impl.RG
open Dimers
open scoped BigOperators

/-- Periodization commutes with the complete selected-column external
operation, including the identity complement. -/
theorem torusFirstTrees_fatExternalColumn_imageSum
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ)
    (hf : Summable fun x => ‖firstIntegrationExternalKernel w ζ d 0 x‖)
    (x : ℤ × ℤ) :
    (∑ i, selectedPatchMatrix S w i j *
      firstStepTwistedImageSum Γ τ (firstIntegrationExternalKernel w ζ d 0)
        (selectedPatchFourierCoord (-S.black i) - (firstBalanceBlackCentre S j - x))) =
      firstStepTwistedImageSum Γ τ (firstBalanceBlackKernel S w ζ d j) x := by
  let f := firstIntegrationExternalKernel w ζ d 0
  let z i := selectedPatchFourierCoord (-S.black i) - (firstBalanceBlackCentre S j - x)
  let F (i : Fin n) (γ : Γ) := selectedPatchMatrix S w i j * (τ γ * f (z i + γ.val))
  have hF (i : Fin n) : Summable (F i) := by
    have hinj : Function.Injective (fun γ : Γ => z i + γ.val) :=
      fun γ δ h => Subtype.ext (add_left_cancel h)
    have hsum : Summable (fun γ : Γ => ‖τ γ * f (z i + γ.val)‖) := by
      simpa only [norm_mul, hτ, one_mul, Function.comp_def, f] using hf.comp_injective hinj
    exact hsum.of_norm.mul_left _
  calc
    _ = ∑ i : Fin n, ∑' γ : Γ, F i γ := by
      unfold firstStepTwistedImageSum F f z
      simp only [tsum_mul_left]
    _ = ∑' γ : Γ, ∑ i : Fin n, F i γ :=
      (Summable.tsum_finsetSum (fun i _ => hF i)).symm
    _ = _ := by
      unfold firstStepTwistedImageSum firstBalanceBlackKernel
      apply tsum_congr
      intro γ
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hshift : z i + γ.val = selectedPatchFourierCoord (-S.black i) -
          (firstBalanceBlackCentre S j - (x + γ.val)) := by
        dsimp [z]
        abel
      simp only [F, hshift, f]
      ring

/-- The actual ordinary white kernel and the complete black patch
kernel have their uniform torus weighted costs. For an interior black
column the cost gains the full cutoff-radius factor. -/
theorem torusFirstTrees_fatExternalChartCosts
    (w : LiquidHoneycombWeights) (ζ : FirstParametersProfile) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ d a : ℝ,
      0 < d → d ≤ 1 / 2 → 0 ≤ a → a ≤ 1 → a < c * Real.sqrt d / 2 →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar Γ ℂ) (_hτ : ∀ γ, ‖τ γ‖ = 1),
      firstStepTorusWeightedNorm Γ a
        (infraredTwistedPeriodization Γ τ (firstIntegrationExternalKernel w ζ.toFun (2 * d) 0)) ≤ C ∧
      ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n),
        let col := infraredTwistedPeriodization Γ τ (firstBalanceBlackKernel S w ζ.toFun (2 * d) i)
        firstStepTorusWeightedNorm Γ a col ≤ C ∧
          (S.IsWhiteInterior i → firstStepTorusWeightedNorm Γ a col ≤ C * d) := by
  obtain ⟨C, c, hC, hc, hcost⟩ := firstBalanceExternalCosts w ζ.gevrey ζ.support ζ.plateau
  refine ⟨C, c, hC, hc, ?_⟩
  intro d a hd hd₁ ha ha₁ had Γ inst τ hτ
  obtain ⟨hwsum, hw, hblack⟩ := hcost d a hd hd₁ ha ha₁ had
  have hw' := torusFirstStep_twistedKernel_weightedNorms Γ τ hτ a ha _ hwsum
  refine ⟨hw'.trans hw, ?_⟩
  intro n t S i
  obtain ⟨hbsum, hb, hi⟩ := hblack n t S i
  have hb' := torusFirstStep_twistedKernel_weightedNorms Γ τ hτ a ha _ hbsum
  exact ⟨hb'.trans hb, fun hI => hb'.trans (hi hI)⟩

end TiltedIsing.Impl.RG
