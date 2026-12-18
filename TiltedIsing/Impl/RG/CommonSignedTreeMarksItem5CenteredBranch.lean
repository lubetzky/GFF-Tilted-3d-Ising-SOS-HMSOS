-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFactors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SelectedChild

import Mathlib.Tactic

/-! # Two paths at a selected signed sine branch -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A selected child replacement at a complete signed sine label,
summed over its displacements before taking the norm. The selected
lines and the surviving residual factors are estimated directly from
one primitive shell control. The recursive child majorants are the
only positive row inputs. Coincident descents use the shared reserve
in `item5BranchPathWeight`. -/
theorem item5_signedSineBranch_child_le_of_child_bounds
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {ω s c₁ cΓ M κ τ : ℝ} (S : SineBranchShellControl g ω s c₁ cΓ M)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hω : κ + τ ≤ ω)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (u : h.1.val → ℝ)
    (z : Fin (q + q + n) → JetLeg × Pt) (axis axis' : Fin q → Option (Fin 2))
    (y : Fin (m + 1) → Pt) (owner : Fin (m + 1) → Fin (r + 1))
    (j : ℕ) (T : Fin (r + 1) → OccurrenceTree)
    (i k : Fin (r + 1)) (f : Located (T i)) (g' : Located (T k))
    (hT : (vertexShape h.1.val h.2.val j T).ScalesOrdered)
    (K K' : Fin (r + 1) → ℂ) (A : Fin (r + 1) → ℝ)
    (hc : ∀ l, ‖item5ChildMarkFactors K K' i l‖ *
      Real.exp ((κ + τ) * wickSpatialLength (item5ChildSites a s (Prod.snd ∘ z) y owner l)) ≤
        A l * item5BranchPathWeight (7 / 8) j T i k f g' l) :
    let l (b : Fin q) := z (Fin.castAdd n (Fin.castAdd q b))
    let m' (b : Fin q) := z (Fin.castAdd n (Fin.natAdd q b))
    let L (b : Fin q) := item5CenteredLegCost S.radius s (axis b) (l b).1
    let R (b : Fin q) := item5CenteredLegCost S.radius s (axis' b) (m' b).1
    let C (v w : Fin q → Bool) : Matrix (Fin q) (Fin q) ℂ := fun b d =>
      g.value ((l b).1, sineWickSite (axis b) (l b).2 (v b))
        ((m' d).1, sineWickSite (axis' d) (m' d).2 (w d))
    let P := wickSpatialSites s (Fin.append (fun b => (z (Fin.natAdd (q + q) b)).2) y)
    let v := (vertexShape h.1.val h.2.val j T).meetingScale (.descend i f) (.descend k g')
    ∀ x ∈ P, ∀ x' ∈ P,
      ‖∑ b : Fin q → Bool, ∑ d : Fin q → Bool,
        ((∏ l, (sineWickWeight (axis l) (b l) : ℂ)) *
          (∏ l, (sineWickWeight (axis' l) (d l) : ℂ))) *
          item5WickChildChange a h u (C b d) K K' i‖ *
        (Real.exp (κ * wickSpatialLength P) * Real.exp (τ * Real.sqrt (dist x x'))) ≤
      (memory (1 / 4) j f.scale * memory (1 / 4) j g'.scale) *
        (memory (5 / 8) v f.scale * memory (5 / 8) v g'.scale * memory (3 / 8) j v) *
        (((cΓ * s) ^ (q - h.1.val.toList.length) *
          ((∏ b, L (contractionResidualBlack h.2.val b)) *
            ∏ d, R (contractionResidualWhite h.2.val d))) *
          (∏ b, A b) * ∏ d : Fin h.1.val.toList.length,
            (c₁ / s) * L (jetKernelOneStepHistoryBlackEmbedding h.2.val d) *
              R (jetKernelOneStepHistoryWhiteEmbedding h.2.val d)) := by
  intro l m' L R C P v x hx x' hx'
  let E : Matrix (Fin q) (Fin q) ℂ := fun b d =>
    sineWickCovariance g.value (axis b) (axis' d) (l b) (m' d)
  let black := jetKernelOneStepHistoryBlackEmbedding h.2.val
  let white := jetKernelOneStepHistoryWhiteEmbedding h.2.val
  let line d := E (black d) (white d)
  let B := (cΓ * s) ^ (q - h.1.val.toList.length) *
    ((∏ b, L (contractionResidualBlack h.2.val b)) *
      ∏ d, R (contractionResidualWhite h.2.val d))
  let D := (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex E u h.2.val).det
  have hsum := item5_wickChildChange_sum_displacements a h u
    (fun l b => (sineWickWeight (axis l) b : ℂ))
    (fun l b => (sineWickWeight (axis' l) b : ℂ))
    (fun b d v w => g.value ((l b).1, sineWickSite (axis b) (l b).2 v)
      ((m' d).1, sineWickSite (axis' d) (m' d).2 w)) K K' i
  change (∑ b : Fin q → Bool, ∑ d : Fin q → Bool,
      ((∏ l, (sineWickWeight (axis l) (b l) : ℂ)) *
        (∏ l, (sineWickWeight (axis' l) (d l) : ℂ))) *
        item5WickChildChange a h u (C b d) K K' i) =
      item5WickChildChange a h u E K K' i at hsum
  rw [hsum, item5WickChildChange, jetKernelOneStep_history_covariance_prod]
  have hD : ‖D‖ ≤ B := item5_centeredResidual_det_le S a h u axis axis' l m'
  have hline (d : Fin h.1.val.toList.length) :
      ‖line d‖ * Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) d).1
        (wickLineSites h.2.val (Prod.snd ∘ z) d).2) ≤
      (c₁ / s) * L (black d) * R (white d) :=
    item5_centeredLine_norm_mul_weight_le S ((add_nonneg hκ hτ).trans hω) hω
      (axis (black d)) (axis' (white d)) (l (black d)).1 (m' (white d)).1
      (l (black d)).2 (m' (white d)).2
  exact item5_jointCover_weightedChildMark_le_of_factors a h s κ τ S.shell.scale_pos hκ hτ
    (Prod.snd ∘ z) y owner j T i k f g' hT K K' A line D _ B hD hc hline x hx x' hx'

end TiltedIsing.Impl.RG.Packet3
