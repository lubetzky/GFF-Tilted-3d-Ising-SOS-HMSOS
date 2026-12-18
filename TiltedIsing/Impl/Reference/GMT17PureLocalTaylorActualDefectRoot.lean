-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualDefectRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectRootSum

/-! # Rooted defect estimates without a scale-dependent convergence radius

For the scale-one selected-line envelope the inverse rescaled cell area
from each line cancels the cell area from one incoming support. After
this cancellation the perturbative ratio has no grid or shell index.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The rooted support envelope of the actual selected-line defect has
a geometric ratio independent of the shell index and the mesh. The
root keeps its cell area and the explicit finite-size prefactor. -/
theorem rootedTaylorDefect_gridOrder_le_of_supportEnvelope {C b H : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ,
      (L / (2 : ℝ)^k) / N ≤ H → ∀ {r : ℕ}
      (B : Finset (Fin (2*taylorJetDim N)) → ℝ≥0∞) {a η δ : ℝ}
      (ha : 0 < a) (hη : 0 < η) (hδ : 0 ≤ δ),
    let ℓ := L / (2 : ℝ)^k
    let cell := (ℓ/N)^2
    let X (g : Fin (2*taylorJetDim N)) :=
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
    let line i j := 2 * ENNReal.ofReal (taylorDefectLine C b ℓ (X i) (X j))
    (∀ g, (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
      (B S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ * cell)) →
    ∀ (g : Fin (2*taylorJetDim N)) (K : ℝ≥0∞)
      (F : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → ℝ≥0∞)
      (n : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → ℕ),
    (∀ τ, g ∈ τ 0 → F τ ≠ 0 → r ≤ ∑ i, (τ i).card ∧ n τ ≤ ∑ i, (τ i).card) →
    (∀ τ, g ∈ τ 0 → F τ ≤
      ENNReal.ofReal ((r : ℝ) + (n τ : ℝ)^2 + 1) * (K / (ENNReal.ofReal ℓ)^2) *
        (∏ i, B (τ i)) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge line (τ (firstTreeLabelledParent T j)) (τ j.succ)) →
    (∑ τ : Fin (r+1) → Finset (Fin (2*taylorJetDim N)), if g ∈ τ 0 then F τ else 0) ≤
      (ENNReal.ofReal (1 + η⁻¹ + 2/η^2) * (K / (ENNReal.ofReal ℓ)^2)) *
        ((r.factorial : ℝ≥0∞) *
          (ENNReal.ofReal (δ * cell) * (4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a))^r)) := by
  obtain ⟨D, hD, hrow⟩ := taylorDefectLine_gridRow_le hC hb hH
  refine ⟨D, hD, ?_⟩
  intro L hL N hN k hm r B a η δ ha hη hδ ℓ cell X line hB g K F n hsize hF
  have hℓ : 0 < ℓ := div_pos hL (by positivity)
  have hcell : 0 < cell := sq_pos_of_pos (div_pos hℓ (Nat.cast_pos.mpr hN))
  have hcancel : ENNReal.ofReal (D / cell) * ENNReal.ofReal (δ * cell) =
      ENNReal.ofReal (D * δ) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hD.le hcell.le)]
    congr 1
    rw [mul_left_comm (D / cell) δ, div_mul_cancel₀ _ hcell.ne', mul_comm]
  have h := rootedTaylorDefect_le_of_supportEnvelope line B ha (hrow hL hN k hm)
    hη hB g (ENNReal.ofReal ℓ) K F n hsize hF
  rw [hcancel] at h
  exact h

end TiltedIsing.Impl.Reference.GMT20Parameters
