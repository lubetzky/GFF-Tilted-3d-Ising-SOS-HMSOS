-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCumulantSupport

/-! # Summing signed defects over the Wick history index

At fixed incoming words the determinant comparison yields a common
factor for all compatible selected contractions. The remaining
positive endpoint weights sum over the actual Wick history index
and then over the labelled spanning trees.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG

/-- The actual finite tree and history sum inherits the support
majorant from a per-history bound with a common determinant cost. -/
theorem sum_norm_taylorWickDefect_le_of_history_bounds {X : Type*} {r q : ℕ}
    (b w : Fin q → Fin (r+1)) (C : Matrix (Fin q) (Fin q) ℂ)
    (F : ∀ T : Finset (ForestPair (Fin (r+1))), ContractionHistory q T.toList.length → ℂ)
    (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ T ∈ wickSpanningTrees, ∀ h ∈ compatibleContractionHistories T.toList b w,
      ‖F T h‖ ≤ A * ‖contractionCovarianceProduct C h‖)
    (black white : Fin q → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => (b i, black i)))
    (hw : Function.Injective (fun j => (w j, white j)))
    (hblack : ∀ i, black i ∈ support (b i))
    (hwhite : ∀ j, white j ∈ support (w j))
    (hC : ∀ i j, ENNReal.ofReal ‖C i j‖ ≤ k (black i) (white j)) :
    ENNReal.ofReal (∑ T ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories T.toList b w,
      ‖F T h‖) ≤ ENNReal.ofReal A *
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  classical
  calc
    _ ≤ ENNReal.ofReal (A * firstTreeEndpointSum b w C) := by
      apply ENNReal.ofReal_le_ofReal
      rw [firstTreeEndpointSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun T hT => ?_
      calc
        _ ≤ ∑ h ∈ compatibleContractionHistories T.toList b w,
            A * ‖contractionCovarianceProduct C h‖ := Finset.sum_le_sum (hF T hT)
        _ ≤ A * (T.toList.map fun e => firstTreeEdgeWeight e b w C).prod := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (firstTreeHistoryNormSum_le T.toList b w C) hA
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hA]
      exact mul_le_mul' le_rfl (firstTreeEndpointSum_le_supportProducts b w C black white support
        k hsymm hb hw hblack hwhite hC)

/-- Sum finite nonnegative history activities with the same support bound
as for complex coefficients. -/
theorem sum_taylorWickActivity_le_of_history_bounds {X : Type*} {r q : ℕ}
    (b w : Fin q → Fin (r+1)) (C : Matrix (Fin q) (Fin q) ℂ)
    (F : ∀ T : Finset (ForestPair (Fin (r+1))), ContractionHistory q T.toList.length → ℝ≥0∞)
    (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ T ∈ wickSpanningTrees, ∀ h ∈ compatibleContractionHistories T.toList b w,
      F T h ≤ ENNReal.ofReal (A * ‖contractionCovarianceProduct C h‖))
    (black white : Fin q → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => (b i, black i)))
    (hw : Function.Injective (fun j => (w j, white j)))
    (hblack : ∀ i, black i ∈ support (b i))
    (hwhite : ∀ j, white j ∈ support (w j))
    (hC : ∀ i j, ENNReal.ofReal ‖C i j‖ ≤ k (black i) (white j)) :
    (∑ T ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories T.toList b w, F T h) ≤
      ENNReal.ofReal A *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  classical
  let G (T : Finset (ForestPair (Fin (r+1)))) (h : ContractionHistory q T.toList.length) : ℂ :=
    (F T h).toReal
  have hn T (h : ContractionHistory q T.toList.length) : ‖G T h‖ = (F T h).toReal := by
    rw [show G T h = ((F T h).toReal : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hG T (hT : T ∈ wickSpanningTrees) h
      (hh : h ∈ compatibleContractionHistories T.toList b w) :
      ‖G T h‖ ≤ A * ‖contractionCovarianceProduct C h‖ := by
    rw [hn]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA (norm_nonneg _)) (hF T hT h hh)
  refine le_trans (le_of_eq ?_)
    (sum_norm_taylorWickDefect_le_of_history_bounds b w C G A hA hG
      black white support k hsymm hb hw hblack hwhite hC)
  rw [ENNReal.ofReal_sum_of_nonneg (fun T _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [hn, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hF T hT h hh))]

end TiltedIsing.Impl.Reference.SiteCluster
