-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksHistoryRelaxation
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsVertex
import Mathlib.Tactic

/-! # Support-product bound for the actual signed correction channels -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators ENNReal

/-- On a complete field placement the fixed-scale BBF channels are
bounded by the support-tree products, with exactly the surviving
Gram pairs. At a scale at most one, their jet powers only improve
the bound. -/
theorem correctionBBF_le_supportProducts
    {X : Type*} {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (z : Fin (q+q) → JetLeg × (ℤ × ℤ))
    (S : Fin (r+1) → Finset FieldOccurrence) (hS : ∀ v, (S v).Nonempty)
    (black : ∀ i : Fin q, {x // x ∈ S (f.blackVertex i)})
    (white : ∀ j : Fin q, {x // x ∈ S (f.whiteVertex j)})
    (U : Finset FieldOccurrence) (hU : U.Nonempty) (hcover : U ⊆ Finset.univ.biUnion S)
    (a : ℝ) (ha : 0 ≤ a)
    (blackSite whiteSite : Fin q → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => (f.blackVertex i,blackSite i)))
    (hw : Function.Injective (fun j => (f.whiteVertex j,whiteSite j)))
    (hblack : ∀ i, blackSite i ∈ support (f.blackVertex i))
    (hwhite : ∀ j, whiteSite j ∈ support (f.whiteVertex j))
    (hC : ∀ i j, ENNReal.ofReal (‖jetKernelOneStepCovariance g.value z i j‖ *
      Real.exp (2*a*occurrenceEdgeCost (black i).val (white j).val)) ≤
        k (blackSite i) (whiteSite j)) :
    let C := jetKernelOneStepCovariance g.value z
    ENNReal.ofReal (∑ T ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories T.toList f.blackVertex f.whiteVertex,
        ‖renormalizedVertexBBFChannel f C T h‖ * Real.exp (a * anchoredTreeLength U)) ≤
      ENNReal.ofReal ((cΓ*s)^(q-r) * (∏ v, Real.exp (2*a*anchoredTreeLength (S v)))) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  classical
  intro C
  let D := (cΓ*s)^(q-r)
  have hD : 0 ≤ D := pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _
  have hbound (T : Finset (ForestPair (Fin (r+1)))) (hT : T ∈ wickSpanningTrees)
      (h : ContractionHistory q T.toList.length) :
      ‖renormalizedVertexBBFChannel f C T h‖ ≤ ‖contractionCovarianceProduct C h‖ * D := by
    refine (Packet3.bbfChannel_norm_le_gram G f z T hT h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_of_le_one_right hD (pow_le_one₀ G.scale_pos.le hs₁)
  have hsum :
      (∑ T ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories T.toList f.blackVertex f.whiteVertex,
          ‖renormalizedVertexBBFChannel f C T h‖ * Real.exp (a * anchoredTreeLength U)) ≤
      D * ∑ T ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories T.toList f.blackVertex f.whiteVertex,
          ‖contractionCovarianceProduct C h‖ * Real.exp (a * anchoredTreeLength U) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun h _ =>
      (mul_le_mul_of_nonneg_right (hbound T hT h) (Real.exp_nonneg _)).trans_eq (by ring)
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hD, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (correctionHistories_le_supportProducts S hS (fun i => ⟨f.blackVertex i, black i⟩)
      (fun j => ⟨f.whiteVertex j, white j⟩) C U hU hcover a ha blackSite whiteSite
      support k hk hb hw hblack hwhite hC) bot_le

end TiltedIsing.Impl.RG.P188
