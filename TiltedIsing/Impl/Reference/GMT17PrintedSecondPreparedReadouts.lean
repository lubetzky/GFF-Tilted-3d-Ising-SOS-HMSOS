-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondWickReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareOrdering
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import Mathlib.Tactic

/-! # All-order readout bounds at the prepared native point kernel

The generated top potential supplies both the pinned support activity
and the guarded incoming ratio used by the first inner line.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem planeDifferenceWeight_neg (e x : Position) :
    planeDifferenceWeight e (-x) = -planeDifferenceWeight e x := by
  have h₁ : (-x = e) ↔ x = -e := neg_eq_iff_eq_neg
  have h₂ : (-x = -e) ↔ x = e := neg_inj
  rw [planeDifferenceWeight, planeDifferenceWeight, if_congr h₁ rfl rfl, if_congr h₂ rfl rfl]
  ring

private theorem planeKineticKernel_swap (K : PlaneKernel) (w : Fin 2 → Leg) :
    planeKineticKernel K (w ∘ Equiv.swap 0 1) = -planeKineticKernel K w := by
  have h₀ : (w ∘ Equiv.swap 0 1) 0 = w 1 := by simp
  have h₁ : (w ∘ Equiv.swap 0 1) 1 = w 0 := by simp
  unfold planeKineticKernel
  rw [h₀, h₁]
  by_cases h : (w 0).2 = (w 1).2
  · rw [ite_eq_left h, ite_eq_left h.symm]
    dsimp only
    rw [show (w 0).1 - (w 1).1 = -((w 1).1 - (w 0).1) from (neg_sub _ _).symm,
      planeDifferenceWeight_neg, planeDifferenceWeight_neg, ← h]
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]

private theorem finTwo_perm (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hl (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have h₀ := hl (σ 0)
  have h₁ := hl (σ 1)
  have hd : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (σ.injective h)
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact (hd (h₀.trans h₁.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  · exact (hd (h₀.trans h₁.symm)).elim

/-- The signed quadratic stencil and the degree rescaling preserve
the antisymmetry required by the point-word contraction. -/
theorem planePrepared_alternating_of_alternating {K : PlaneKernel} (hK : PlaneAlternating K) :
    PlaneAlternating (planePrepared K) := by
  intro d w σ
  cases d with
  | zero =>
    rcases finTwo_perm σ with rfl | rfl
    · simp
    · have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      rw [planePrepared, planePrepared, hK 0 w _, hs, planeKineticKernel_swap]
      push_cast
      ring
  | succ d =>
    rw [planePrepared, planePrepared, hK (d + 1) w σ]
    ring

/-- The dressed point-word readouts at the generated second input.
The ratio includes every insertion count. The quartic estimate here
covers all branching orders. The one-insertion quartic is handled
with the high-degree reserve of the prepared input. -/
theorem secondPreparedPoint_readouts_le :
    ∃ r C G : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ G ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      let K := planePrepared U
      let z := planeRatio U
      ‖planeRatio (secondPointFast K z 0)‖ ≤ 8 * C * |bareCoordinate a| ∧
      ‖planeEll (secondPointFast K z 1)‖ ≤ 32 * G * C ^ 2 * |bareCoordinate a| ^ 2 := by
  obtain ⟨R, G, hR, hG, H⟩ := secondPointFast_readouts_le_of_pinned
  obtain ⟨r, C, hr, hC, hp⟩ := secondPreparedKernel_pinned_support_mass_le R hR 1
  let L := 1 + 8 * G * C
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨min r L⁻¹, C, G, lt_min hr (inv_pos.mpr hL), hC, hG, ?_⟩
  intro a ha U K z
  have ha₁ := ha.trans (min_le_left _ _)
  obtain ⟨hz, hpin⟩ := hp a ha₁
  have hKU : PlaneAlternating U := by
    intro d w σ
    have h₁ := planeBare_top_alternating a d w σ
    have h₂ := planeFastContribution_top_alternating a d w σ
    dsimp only [U, Pi.add_apply]
    rw [h₁, h₂]
    exact (mul_add _ _ _).symm
  have hd : 4 * G * (C * |bareCoordinate a|) ≤ 1 / 2 := by
    have hv : |bareCoordinate a| ≤ 1 / L := by
      rw [one_div]
      exact ha.trans (min_le_right _ _)
    have hh := (le_div_iff₀ hL).mp hv
    dsimp only [L] at hh
    nlinarith only [hh, abs_nonneg (bareCoordinate a)]
  obtain ⟨hratio, hell⟩ :=
    H K (planePrepared_alternating_of_alternating hKU) z hz
      (C * |bareCoordinate a|) (by positivity) hd hpin
  exact ⟨hratio.trans_eq (by ring), hell.trans_eq (by ring)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
