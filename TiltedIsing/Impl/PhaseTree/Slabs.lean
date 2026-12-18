-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Geometry
public import TiltedIsing.Impl.PhaseTree.Parity
import Mathlib.Tactic

/-!
# Connectivity of the fixed slabs

The bottom slab is downward closed in the coordinate order, and the top slab
is upward closed. Boxes through the coordinatewise minimum or maximum join
any two cubes in the same slab.
-/

public section

namespace TiltedIsing.Impl

/-- The tilted linear expression appearing in both slab definitions is monotone. -/
theorem slabSlope_mono (n Θ₁ Θ₂ : ℕ+) {c d : ℤ × ℤ × ℤ} (h : c ≤ d) :
    ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ≤
    ((((Θ₁ : ℕ) : ℝ) * ((d.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((d.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hx : (c.1 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast h.1
    linarith only [hx]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hy : (c.2.1 : ℝ) ≤ (d.2.1 : ℝ) := by exact_mod_cast h.2.1
    linarith only [hy]

/-- The bottom slab is downward closed in the coordinate order. -/
theorem inBottomSlab_of_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ) {c d : ℤ × ℤ × ℤ}
    (h : c ≤ d) (hd : InBottomSlab n Θ₁ Θ₂ M d) : InBottomSlab n Θ₁ Θ₂ M c := by
  have hs := slabSlope_mono n Θ₁ Θ₂ h
  have hz : (c.2.2 : ℝ) ≤ (d.2.2 : ℝ) := by exact_mod_cast h.2.2
  unfold InBottomSlab at hd ⊢
  linarith only [hs, hz, hd]

/-- The top slab is upward closed in the coordinate order. -/
theorem inTopSlab_of_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ) {c d : ℤ × ℤ × ℤ}
    (h : c ≤ d) (hc : InTopSlab n Θ₁ Θ₂ M c) : InTopSlab n Θ₁ Θ₂ M d := by
  have hs := slabSlope_mono n Θ₁ Θ₂ h
  have hz : (c.2.2 : ℝ) ≤ (d.2.2 : ℝ) := by exact_mod_cast h.2.2
  unfold InTopSlab at hc ⊢
  linarith only [hs, hz, hc]

/-- Any two cubes of the bottom slab belong to one spin component. -/
theorem sameSpinComponent_bottom (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) {c d : ℤ × ℤ × ℤ}
    (hc : InBottomSlab n Θ₁ Θ₂ M c) (hd : InBottomSlab n Θ₁ Θ₂ M d) :
    SameSpinComponent n Θ₁ Θ₂ σ c d := by
  have h₁ := sameSpinComponent_box n Θ₁ Θ₂ σ (c ⊓ d) c inf_le_left true
    (fun v _ hv ↦ hσ.2.1 _ (inBottomSlab_of_le n Θ₁ Θ₂ M hv hc))
  have h₂ := sameSpinComponent_box n Θ₁ Θ₂ σ (c ⊓ d) d inf_le_right true
    (fun v _ hv ↦ hσ.2.1 _ (inBottomSlab_of_le n Θ₁ Θ₂ M hv hd))
  exact (sameSpinComponent_symm n Θ₁ Θ₂ σ h₁).trans h₂

/-- Any two cubes of the top slab belong to one spin component. -/
theorem sameSpinComponent_top (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) {c d : ℤ × ℤ × ℤ}
    (hc : InTopSlab n Θ₁ Θ₂ M c) (hd : InTopSlab n Θ₁ Θ₂ M d) :
    SameSpinComponent n Θ₁ Θ₂ σ c d := by
  have h₁ := sameSpinComponent_box n Θ₁ Θ₂ σ c (c ⊔ d) le_sup_left false
    (fun v hv _ ↦ hσ.2.2 _ (inTopSlab_of_le n Θ₁ Θ₂ M hv hc))
  have h₂ := sameSpinComponent_box n Θ₁ Θ₂ σ d (c ⊔ d) le_sup_right false
    (fun v hv _ ↦ hσ.2.2 _ (inTopSlab_of_le n Θ₁ Θ₂ M hv hd))
  exact h₁.trans (sameSpinComponent_symm n Θ₁ Θ₂ σ h₂)

/-- The bottom-slab conjunct, with the exact frozen representative. -/
theorem phaseTree_bottom (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) (c : ℤ × ℤ × ℤ)
    (hc : InBottomSlab n Θ₁ Θ₂ M c) :
    SameSpinComponent n Θ₁ Θ₂ σ c
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) :=
  sameSpinComponent_bottom n Θ₁ Θ₂ M σ hσ hc (lowerEnd_inBottomSlab n Θ₁ Θ₂ M)

/-- The top-slab conjunct, with the exact frozen representative. -/
theorem phaseTree_top (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) (c : ℤ × ℤ × ℤ)
    (hc : InTopSlab n Θ₁ Θ₂ M c) :
    SameSpinComponent n Θ₁ Θ₂ σ c (0, 0, (M : ℤ) + 1) :=
  sameSpinComponent_top n Θ₁ Θ₂ M σ hσ hc (upperEnd_inTopSlab n Θ₁ Θ₂ M)

end TiltedIsing.Impl
