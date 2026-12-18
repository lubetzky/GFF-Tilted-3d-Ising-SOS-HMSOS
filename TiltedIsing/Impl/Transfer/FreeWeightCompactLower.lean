-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Promoting a local linear lower bound on a compact set -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

/-- A uniform local lower bound near the zero set extends over a compact domain. -/
theorem compact_global_lower_of_local {X : Type*} [TopologicalSpace X]
    (S : Set X) (hS : IsCompact S) (d f : X → ℝ)
    (hd : Continuous d) (hf : Continuous f) (hd₀ : ∀ x, 0 ≤ d x)
    (hf₀ : ∀ x, 0 ≤ f x)
    (hzero : ∀ x ∈ S, f x = 0 → d x = 0)
    (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hnear : ∀ x ∈ S, d x < r → c * d x ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, C * d x ≤ f x := by
  by_cases hn : S.Nonempty
  · obtain ⟨xmax, hxmax, hmax⟩ := hS.exists_isMaxOn hn hd.continuousOn
    let D := d xmax
    have hD : 0 < D + 1 := by dsimp [D]; linarith [hd₀ xmax]
    let T := S ∩ {x | r ≤ d x}
    have hT : IsCompact T := hS.inter_right (isClosed_le continuous_const hd)
    by_cases htn : T.Nonempty
    · obtain ⟨xmin, hxmin, hmin⟩ := hT.exists_isMinOn htn hf.continuousOn
      have ha : 0 < f xmin := by
        have hz : f xmin ≠ 0 := by
          intro hz
          have he := hzero xmin hxmin.1 hz
          have ht := hxmin.2
          change r ≤ d xmin at ht
          linarith
        exact lt_of_le_of_ne (hf₀ xmin) (Ne.symm hz)
      refine ⟨min c (f xmin / (D + 1)), lt_min hc (div_pos ha hD), ?_⟩
      intro x hx
      by_cases hdx : d x < r
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hd₀ x)).trans (hnear x hx hdx)
      · have hxT : x ∈ T := ⟨hx, le_of_not_gt hdx⟩
        have hlow : f xmin ≤ f x := hmin hxT
        have hhigh : d x ≤ D + 1 := by
          have h := hmax hx
          change d x ≤ D at h
          linarith
        calc
          min c (f xmin / (D + 1)) * d x ≤ (f xmin / (D + 1)) * d x :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (hd₀ x)
          _ ≤ (f xmin / (D + 1)) * (D + 1) :=
            mul_le_mul_of_nonneg_left hhigh (div_pos ha hD).le
          _ = f xmin := div_mul_cancel₀ _ (ne_of_gt hD)
          _ ≤ f x := hlow
    · refine ⟨c, hc, fun x hx => hnear x hx ?_⟩
      by_contra hdx
      exact htn ⟨x, hx, le_of_not_gt hdx⟩
  · exact ⟨1, zero_lt_one, fun x hx => False.elim (hn ⟨x, hx⟩)⟩

end TiltedIsing.Impl.Transfer
