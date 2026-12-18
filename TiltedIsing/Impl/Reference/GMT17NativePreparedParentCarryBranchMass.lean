-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryMemory
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentMixedArity
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # First reception of a carry mark in an ordered branching parent -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The mark occurs at its specified address and has the signed
four-leg representative at the receiving scale. -/
@[expose] noncomputable def preparedParentSingleCarryMark
    (D : InfraredShellData) (l : ℕ) {I : Type} [DecidableEq I] (a : I) (w : ℂ) (i : I) :
    JetKernel chartCellFermi :=
  if i = a then preparedParentCarryKernel (chartCellSamplingRadius D l) w
  else JetKernel.zero chartCellFermi

/-- For one signed carry occurrence, the complete ordered branching
series at the first receiver costs the receiving radius once and
one additional activity from the unchanged children. The positive
input mass here is that of both sides of the same prepared parent. -/
theorem preparedParentCarryBranch_sum_pretrimNorm_le_of_childMass :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (D : InfraredShellData) (k l : ℕ), 1 ≤ k → k ≤ l →
      ∀ (κ b c₁ cΓ Cs ε : ℝ) (ζ : ℂ), κ ≤ κ₀ →
      ∀ (G : JetKernelIntegration chartCellFermi),
        G.OneStepEstimate l κ b (infraredScale D l) c₁ cΓ Cs ε ζ →
        ‖ζ - 1‖ ≤ ε →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        ∀ {I : Type} [DecidableEq I] (a : I)
          (canonical printed : I → JetKernel chartCellFermi) (w : ℂ) (x : ℝ),
        0 ≤ x → 0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
        (∑' i, (canonical i).normAt κ b (infraredScale D l)) +
          (∑' i, (printed i).normAt κ b (infraredScale D l)) ≤ ENNReal.ofReal x →
        let mark := preparedParentSingleCarryMark D l a w
        (∑' t, (preparedParentOrderedBranchTerm G l canonical printed mark ζ t).pretrimNorm
          κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * (c₁ / cΓ) * b ^ 4 * x * ‖w‖ *
            (radius k * (radius l / radius k))) := by
  obtain ⟨C, κ₀, hC, hκ₀, hbound⟩ := preparedParentCarryKernel_receiving_bound
  refine ⟨4 * C, κ₀, by positivity, hκ₀, ?_⟩
  intro D k l hk hkl κ b c₁ cΓ Cs ε ζ hκ G hA hζ hreserve I _ a canonical printed w x hx
    hlam hsmall hSides mark
  let s := infraredScale D l
  let m := C * b ^ 4 * ‖w‖ * (radius k * (radius l / radius k))
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hrl : 0 < radius l := by unfold radius; positivity
  have hrk : 0 < radius k := by unfold radius; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hM : (∑' i, (mark i).normAt κ b s) ≤ ENNReal.ofReal m := by
    rw [tsum_eq_single a]
    · rw [show mark a = preparedParentCarryKernel (chartCellSamplingRadius D l) w by
        simp [mark, preparedParentSingleCarryMark]]
      exact (JetKernel.normAt_le_of_spatialWeight_le _ hs.le hκ).trans
        (hbound D k l hk hkl b w)
    · intro i hi
      simp [mark, preparedParentSingleCarryMark, hi, JetKernel.zero_normAt]
  refine (preparedParentOrderedBranch_sum_pretrimNorm_le_of_childMass G l κ b s c₁ cΓ Cs ε ζ
    hA hζ hreserve canonical printed mark x m hx hm hSides hM hlam hsmall).trans_eq ?_
  congr 1
  dsimp only [m]
  ring

end TiltedIsing.Impl.Reference.GMT17NativeShell
