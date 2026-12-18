-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
public import TiltedIsing.External.Defs.HexVertex
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.Defs
import Mathlib.Tactic

/-! # Finite component assembly in the physical S-8 chart -/

public section

open TiltedIsing.Impl.Lozenge
open Filter

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)))

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

/-- Assemble finitely many already-proved component caps into the exact
finite-volume chart-mass shape consumed. The decomposition is at
the signed-readout level, and each component is normed only after its own
history and image sums have been taken. -/
theorem physicalT3_uvSectionS8Mass_of_finiteComponentCaps
    {Γ : AddSubgroup (ℤ × ℤ)} (κ ρ scale period C rate δ : ℝ)
    (hρ : 0 < ρ) (hscale : 0 < scale) (hδ : 0 ≤ δ)
    {A : Type*} [Fintype A] [DecidableEq A]
    (componentBudget : A → ℝ)
    (hBudgetSum : ∑ a : A, componentBudget a ≤ C)
    (comparison : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (component : A → Window → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hdecomp : ∀ t k j, comparison t k j = ∑ a : A, component a t k j)
    (hcomponent : ∀ a, ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ),
      ∀ᶠ t in 𝓕,
        ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          ‖component a t p.1 p.2‖ ≤
            componentBudget a * δ * Real.exp (-rate * Real.sqrt (period * scale))) :
    ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in 𝓕,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
        ‖comparison t p.1 p.2‖ ≤
          C * δ * Real.exp (-rate * Real.sqrt (period * scale)) := by
  intro I
  have hEvent : ∀ᶠ t in 𝓕, ∀ a ∈ Finset.univ,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
        ‖component a t p.1 p.2‖ ≤
          componentBudget a * δ * Real.exp (-rate * Real.sqrt (period * scale)) := by
    apply (Filter.eventually_all_finset Finset.univ).2
    intro a ha
    exact hcomponent a I
  filter_upwards [hEvent] with t ht
  calc
    ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
        ‖comparison t p.1 p.2‖
      = ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          ‖∑ a : A, component a t p.1 p.2‖ := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [hdecomp t p.1 p.2]
    _ ≤ ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          ∑ a : A, ‖component a t p.1 p.2‖ := by
            apply Finset.sum_le_sum
            intro p hp
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
              (le_of_lt (finiteVolumeJetChartWeight_pos Γ κ ρ scale hρ hscale p.2))
    _ = ∑ p ∈ I, ∑ a : A, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          ‖component a t p.1 p.2‖ := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mul_sum]
    _ = ∑ a : A, ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          ‖component a t p.1 p.2‖ := by
            exact Finset.sum_comm (s := I) (t := Finset.univ)
              (f := fun p a => finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
                ‖component a t p.1 p.2‖)
    _ ≤ ∑ a : A, componentBudget a * δ *
          Real.exp (-rate * Real.sqrt (period * scale)) := by
            apply Finset.sum_le_sum
            intro a ha
            exact ht a (Finset.mem_univ a)
    _ = (∑ a : A, componentBudget a) *
          (δ * Real.exp (-rate * Real.sqrt (period * scale))) := by
            calc
              _ = ∑ a : A, componentBudget a *
                    (δ * Real.exp (-rate * Real.sqrt (period * scale))) := by
                      apply Finset.sum_congr rfl
                      intro a ha
                      ring
              _ = _ := by rw [Finset.sum_mul]
    _ ≤ C * (δ * Real.exp (-rate * Real.sqrt (period * scale))) :=
          mul_le_mul_of_nonneg_right hBudgetSum
            (mul_nonneg hδ (le_of_lt (Real.exp_pos _)))
    _ = C * δ * Real.exp (-rate * Real.sqrt (period * scale)) := by ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
