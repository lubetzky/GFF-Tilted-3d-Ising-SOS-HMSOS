-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPinnedReplacement
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Rooted summation of square-torus Taylor replacements

The input support is the set of grid points of the word. Pinning by
grid point accounts for all retained labels, including labels changed
at the anchor. A sampler can also contribute to the pin at its own
output grid point.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open SiteCluster

/-- A pointwise anchored estimate implies a uniform pinned estimate
for the sum of replacements. The input coefficient may already carry
the valence, diameter and displacement-moment factors. -/
theorem sum_pinned_taylorAnchorKernel_le {a H : ℝ} (ha : 0 < a) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {N : ℕ}, 0 < N → ℓ / N ≤ H →
      ∀ {I : Type} [Fintype I] (support : I → Finset (Fin N × Fin N))
        (anchor : I → Fin N × Fin N), (∀ i, anchor i ∈ support i) →
        ∀ (activity : I → ℝ), (∀ i, 0 ≤ activity i) →
          ∀ (cost : I → (Fin N × Fin N) → ℝ) (δ : ℝ),
          (∀ g, (∑ i ∈ Finset.univ.filter (fun i => g ∈ support i), activity i) ≤ δ) →
          (∀ i j, cost i j ≤ activity i * taylorAnchorKernel a ℓ N (samplePoint ℓ N (anchor i)) j) →
          ∀ g : Fin N × Fin N,
            (∑ i, ∑ j, if g ∈ support i ∨ j = g then cost i j else 0) ≤ δ * C := by
  obtain ⟨R, hR, hrow⟩ := sum_taylorAnchorKernel_le ha hH
  obtain ⟨C, hC, hcolumn⟩ := sum_taylorAnchorKernel_column_le ha hH
  refine ⟨R + C, add_pos hR hC, ?_⟩
  intro ℓ hℓ N hN hmesh I _ support anchor hs activity hact cost δ hinput hpoint g
  let K (i j : Fin N × Fin N) := taylorAnchorKernel a ℓ N (samplePoint ℓ N i) j
  apply sum_pinned_replacement_le support anchor hs activity hact cost K hR.le
    (fun i j => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hinput _ hpoint _ g
  · intro i
    calc
      _ ≤ ∑ j, activity i * K (anchor i) j := Finset.sum_le_sum fun j _ => hpoint i j
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow hℓ hN hmesh _) (hact i)
  · exact hcolumn hℓ hN hmesh

end TiltedIsing.Impl.Reference.GMT20Parameters
