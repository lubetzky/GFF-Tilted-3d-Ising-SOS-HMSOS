-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVAlternationPin
import Mathlib.Tactic

/-! # The chart mass of a signed sum over the receiving orderings with an ordering-dependent window

The same-tree comparison cuts the history sum at a length that depends on the slot `σ⁻¹ 0` assigned to
the pinned receiving coordinate, so the signed sum over the orderings `σ` of the receiving word has a
window `W (σ⁻¹ 0)` that depends on the ordering only through that slot. The chart weighted `ℓ¹` mass of
the pinned coefficients of degree `n + 2` of such a sum is `ρ^(n+2) s^((n+2)/2 - 2)` times the largest
pinned mass of the windows `W i` over the receiving words with the origin at the slot `i`; the
factorial of the chart weight cancels the `(n + 2)!` orderings. This is
`uvPinnedWindow_chartMass_le` for a family of windows. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- **Chart mass of a signed sum over the orderings with a slot-dependent window.** If the pinned
chart mass of `W i` at the slot `i` is at most `B` for every slot `i`, the chart weighted `ℓ¹` mass of
`(∑_σ sign σ W (σ⁻¹ 0) (z ∘ σ)) / ∏ gauge` over the pinned receiving words of degree `n + 2` is at most
`ρ^(n+2) s^((n+2)/2 - 2) B`. -/
theorem uvSlottedAlt_chartMass_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (hτ : ∀ w x, ‖G.flavorTwist D w x‖ = 1) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ)
    (W : Fin (n + 2) → (Fin (n + 2) → JetLeg × Q[T]) → ℂ) {B : ℝ}
    (hB : ∀ i : Fin (n + 2),
      (∑ z : Fin (n + 2) → JetLeg × Q[T],
        if (z i).2 = 0 then uvChartWordWeight Γ[T] κ s z * ‖W i z‖ else 0) ≤ B) :
    (∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → Q[T],
      finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, α, q⟩ *
        ‖(∑ σ : Equiv.Perm (Fin (n + 2)), (σ.sign : ℂ) *
            W (σ.symm 0) ((fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i)) ∘ σ)) /
          ∏ j : Fin (n + 1), finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (α j.succ).1 (q j)‖) ≤
      ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) * B := by
  have hf : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  have hgauge (α : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → Q[T]) :
      ‖∏ j : Fin (n + 1), finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (α j.succ).1 (q j)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => finiteVolumeBBFLegGauge_norm _ _ hτ _ _
  set X : (Fin (n + 2) → JetLeg × Q[T]) → ℂ := fun z =>
    ∑ σ : Equiv.Perm (Fin (n + 2)), (σ.sign : ℂ) * W (σ.symm 0) (z ∘ σ) with hX
  set c₀ : ℝ := ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hterm (α : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → Q[T]) :
      finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, α, q⟩ *
        ‖(∑ σ : Equiv.Perm (Fin (n + 2)), (σ.sign : ℂ) *
            W (σ.symm 0) ((fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i)) ∘ σ)) /
          ∏ j : Fin (n + 1), finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (α j.succ).1 (q j)‖ =
      (c₀ / ((n + 2).factorial : ℝ)) *
        (uvChartWordWeight Γ[T] κ s (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i)) *
          ‖X (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i))‖) := by
    unfold finiteVolumeJetChartWeight uvChartWordWeight
    rw [norm_div, hgauge α q, div_one]
    simp only [hc₀, hX]
    push_cast
    ring
  simp only [hterm]
  calc (∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → Q[T],
        (c₀ / ((n + 2).factorial : ℝ)) *
          (uvChartWordWeight Γ[T] κ s (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i)) *
            ‖X (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q[T]) i))‖))
      = (c₀ / ((n + 2).factorial : ℝ)) *
          ∑ z : Fin (n + 2) → JetLeg × Q[T], if (z 0).2 = 0 then
            uvChartWordWeight Γ[T] κ s z * ‖X z‖ else 0 := by
        rw [uvOrigin_sum_eq n (fun z => uvChartWordWeight Γ[T] κ s z * ‖X z‖), Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
    _ ≤ (c₀ / ((n + 2).factorial : ℝ)) *
          ∑ z : Fin (n + 2) → JetLeg × Q[T], if (z 0).2 = 0 then
            uvChartWordWeight Γ[T] κ s z *
              ∑ σ : Equiv.Perm (Fin (n + 2)), ‖W (σ.symm 0) (z ∘ σ)‖ else 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
        split_ifs
        · refine mul_le_mul_of_nonneg_left ?_ (uvChartWordWeight_nonneg _ hs.le z)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
          rw [norm_mul]
          have : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [this, one_mul]
        · exact le_rfl
    _ = (c₀ / ((n + 2).factorial : ℝ)) *
          ∑ σ : Equiv.Perm (Fin (n + 2)), ∑ z : Fin (n + 2) → JetLeg × Q[T],
            if (z 0).2 = 0 then uvChartWordWeight Γ[T] κ s z * ‖W (σ.symm 0) (z ∘ σ)‖ else 0 := by
        congr 1
        have hz : ∀ z : Fin (n + 2) → JetLeg × Q[T], (if (z 0).2 = 0 then
            uvChartWordWeight Γ[T] κ s z * ∑ σ : Equiv.Perm (Fin (n + 2)), ‖W (σ.symm 0) (z ∘ σ)‖
            else 0) = ∑ σ : Equiv.Perm (Fin (n + 2)), if (z 0).2 = 0 then
              uvChartWordWeight Γ[T] κ s z * ‖W (σ.symm 0) (z ∘ σ)‖ else 0 := by
          intro z
          split_ifs
          · rw [Finset.mul_sum]
          · simp
        simp only [hz]
        exact Finset.sum_comm
    _ = (c₀ / ((n + 2).factorial : ℝ)) *
          ∑ σ : Equiv.Perm (Fin (n + 2)), ∑ y : Fin (n + 2) → JetLeg × Q[T],
            if (y (σ.symm 0)).2 = 0 then uvChartWordWeight Γ[T] κ s y * ‖W (σ.symm 0) y‖ else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        exact uvPerm_pinned_sum (uvChartWordWeight Γ[T] κ s)
          (fun σ z => uvChartWordWeight_comp_perm _ κ s σ z) (W (σ.symm 0)) σ 0
    _ ≤ (c₀ / ((n + 2).factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin (n + 2)), B := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hB _) (by positivity)
    _ = c₀ * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
