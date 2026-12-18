-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionWindowLimit
import Mathlib.Tactic

/-! # Convert an all-order chart sum to the finite S-8 consumer contract -/

public section

open Filter TiltedIsing.Impl.RG
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset TiltedIsing.Impl.Lozenge.HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset TiltedIsing.Impl.Lozenge.HexVertex)))
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A bound on the complete nonnegative chart sum implies the S-8 bound on every finite index set. -/
theorem physicalT3_uvSectionS8Mass_of_allOrderChartSum
    {Γ : AddSubgroup (ℤ × ℤ)} (κ ρ scale period C rate δ : ℝ)
    (hρ : 0 < ρ) (hscale : 0 < scale) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (comparison : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hMass : ∀ᶠ t in 𝓕,
      (∑' p : ℕ × FiniteVolumeJetIndex Γ,
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          ‖comparison t p.1 p.2‖)) ≤
        ENNReal.ofReal (C * δ * Real.exp (-rate * Real.sqrt (period * scale)))) :
    PhysicalT3UVSectionS8Mass Γ κ ρ scale period C rate δ comparison := by
  intro I
  filter_upwards [hMass] with t ht
  let term (p : ℕ × FiniteVolumeJetIndex Γ) : ℝ :=
    finiteVolumeJetChartWeight Γ κ ρ scale p.2 * ‖comparison t p.1 p.2‖
  have hterm (p : ℕ × FiniteVolumeJetIndex Γ) : 0 ≤ term p :=
    mul_nonneg (finiteVolumeJetChartWeight_pos Γ κ ρ scale hρ hscale p.2).le
      (norm_nonneg _)
  have hfinite :
      (∑ p ∈ I, ENNReal.ofReal (term p)) ≤ ∑' p, ENNReal.ofReal (term p) := by
    exact ENNReal.summable.sum_le_tsum I (fun _ _ => zero_le)
  have hreal :
      ENNReal.ofReal (∑ p ∈ I, term p) = ∑ p ∈ I, ENNReal.ofReal (term p) :=
    ENNReal.ofReal_sum_of_nonneg (fun p _ => hterm p)
  have hbound : ENNReal.ofReal (∑ p ∈ I, term p) ≤
      ENNReal.ofReal (C * δ * Real.exp (-rate * Real.sqrt (period * scale))) := by
    rw [hreal]
    exact hfinite.trans ht
  have hReal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC hδ) (Real.exp_nonneg _))).mp hbound
  simpa only [term] using hReal

/-- The iterated order-and-degree chart sum gives the same finite S-8 contract. -/
theorem physicalT3_uvSectionS8Mass_of_nestedAllOrderChartSum
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype Q[Γ]] (κ ρ scale period C rate δ : ℝ)
    (hρ : 0 < ρ) (hscale : 0 < scale) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (comparison : Window → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hMass : ∀ᶠ t in 𝓕,
      (∑' k : ℕ, ∑' n : ℕ,
        ENNReal.ofReal (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[Γ],
          finiteVolumeJetChartWeight Γ κ ρ scale ⟨n, α, q⟩ *
            ‖comparison t k ⟨n, α, q⟩‖)) ≤
        ENNReal.ofReal (C * δ * Real.exp (-rate * Real.sqrt (period * scale)))) :
    PhysicalT3UVSectionS8Mass Γ κ ρ scale period C rate δ comparison := by
  classical
  have hPair : ∀ᶠ t in 𝓕,
      (∑' p : ℕ × FiniteVolumeJetIndex Γ,
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          ‖comparison t p.1 p.2‖)) ≤
        ENNReal.ofReal (C * δ * Real.exp (-rate * Real.sqrt (period * scale))) := by
    filter_upwards [hMass] with t ht
    have hIndex (k : ℕ) :
        (∑' j : FiniteVolumeJetIndex Γ,
          ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ scale j *
            ‖comparison t k j‖)) =
        ∑' n : ℕ, ENNReal.ofReal
          (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[Γ],
            finiteVolumeJetChartWeight Γ κ ρ scale ⟨n, α, q⟩ *
              ‖comparison t k ⟨n, α, q⟩‖) := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro n
      rw [ENNReal.tsum_prod']
      simp_rw [tsum_fintype]
      calc
        _ = ∑ α : Fin (n+2) → JetLeg,
            ENNReal.ofReal (∑ q : Fin (n+1) → Q[Γ],
              finiteVolumeJetChartWeight Γ κ ρ scale ⟨n, α, q⟩ *
                ‖comparison t k ⟨n, α, q⟩‖) := by
              apply Finset.sum_congr rfl
              intro α _
              exact (ENNReal.ofReal_sum_of_nonneg (fun q _ =>
                mul_nonneg (finiteVolumeJetChartWeight_pos Γ κ ρ scale hρ hscale _).le
                  (norm_nonneg _))).symm
        _ = ENNReal.ofReal (∑ α : Fin (n+2) → JetLeg,
            ∑ q : Fin (n+1) → Q[Γ],
              finiteVolumeJetChartWeight Γ κ ρ scale ⟨n, α, q⟩ *
                ‖comparison t k ⟨n, α, q⟩‖) :=
              (ENNReal.ofReal_sum_of_nonneg (fun α _ => Finset.sum_nonneg fun q _ =>
                mul_nonneg (finiteVolumeJetChartWeight_pos Γ κ ρ scale hρ hscale _).le
                  (norm_nonneg _))).symm
    have hProduct :
        (∑' p : ℕ × FiniteVolumeJetIndex Γ,
          ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
            ‖comparison t p.1 p.2‖)) =
        ∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ,
          ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ scale j *
            ‖comparison t k j‖) := ENNReal.tsum_prod'
    rw [hProduct]
    calc
      _ = ∑' k : ℕ, ∑' n : ℕ,
          ENNReal.ofReal (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[Γ],
            finiteVolumeJetChartWeight Γ κ ρ scale ⟨n, α, q⟩ *
              ‖comparison t k ⟨n, α, q⟩‖) := by
            apply tsum_congr
            intro k
            exact hIndex k
      _ ≤ ENNReal.ofReal (C * δ * Real.exp (-rate * Real.sqrt (period * scale))) := ht
  exact physicalT3_uvSectionS8Mass_of_allOrderChartSum κ ρ scale period C rate δ hρ hscale hC hδ
    comparison hPair

end TiltedIsing.Impl.RG.Packet3
