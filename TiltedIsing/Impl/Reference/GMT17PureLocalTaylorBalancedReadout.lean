-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorBalancedDefect
import Mathlib.Analysis.Normed.Group.Basic

/-! # Readout of the signed compatible-history sum -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A linear readout is bounded by the absolute sum of integrals
times the readout on the single retained exterior word. -/
theorem norm_balancedWickSum_readout_le {r n d : ℕ} {colour : Fin n → Bool}
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour)
    (e : Fin n → GeneratorSpace d) (p : Algebra d →ₗ[ℂ] ℂ)
    (F : ∀ T : Finset (ForestPair (Fin (r+1))),
      ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack)
        T.toList.length → (T → ℝ) → ℂ) :
    let role := firstTreeChoiceRole colour E.val
    let f := balancedWickFamily a E
    ‖p (balancedWickSum a E e F)‖ ≤
      ‖p (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
        (e ∘ firstTreeRoleExternalSlot role E.property))‖ *
      ∑ T ∈ wickSpanningTrees,
        ∑ h ∈ compatibleContractionHistories T.toList f.blackVertex f.whiteVertex,
          ‖∫ t in Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1), F T h t‖ := by
  intro role f
  unfold balancedWickSum
  dsimp only
  rw [map_smul, norm_smul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_mul, norm_actualWickHistorySign_eq_one, one_mul]

/-- An exponential bound by the total incoming valence pays the
number of all balanced role choices. Each occurrence has two original
choices, fast or retained. -/
theorem card_balancedWickChoice_le {n : ℕ} (colour : Fin n → Bool) :
    Fintype.card (BalancedWickChoice colour) ≤ 2^n := by
  calc
    _ ≤ Fintype.card (Finset (Fin n)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp

end TiltedIsing.Impl.Reference.SiteCluster
