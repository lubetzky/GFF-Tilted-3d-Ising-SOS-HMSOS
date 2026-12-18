-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
import Mathlib.Tactic

/-! # Exact weighted chart norm of a single finite output degree -/

@[expose] public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Insert the complete finite coefficient row at one output degree. -/
def finiteVolumeJetRowsOfDegree
    (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) :
    FiniteVolumeJetRows Γ :=
  fun k => if h : n = k then h ▸ R else 0

/-- All chart mass of a homogeneous contraction is at its own degree,
and the chart weight is the actual anchored factorial weight. -/
theorem finiteVolumeJetRowsOfDegree_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) :
    finiteVolumeJetRowNorm Γ (finiteVolumeJetRowsOfDegree Γ n R) κ ρ s =
      ENNReal.ofReal (∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 1) → Q[Γ],
        finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩ * ‖R a x‖) := by
  rw [finiteVolumeJetRowNorm_eq_chart_sum Γ _ κ ρ s hρ hs, ENNReal.tsum_sigma']
  rw [tsum_eq_single n]
  · simp only [finiteVolumeJetRowsOfDegree, dite_eq_left True.intro, tsum_fintype, Fintype.sum_prod_type]
    have hnonneg (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
        0 ≤ finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩ * ‖R a x‖ :=
      mul_nonneg (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs ⟨n, a, x⟩).le (norm_nonneg _)
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg (fun x _ => hnonneg a x))]
    apply Finset.sum_congr rfl
    intro a _
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hnonneg a x)]
  · intro k hk
    simp [finiteVolumeJetRowsOfDegree, Ne.symm hk]

/-- Canonical chart placement of a finite homogeneous row. -/
noncomputable def finiteVolumeJetChartOfDegree
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) : FiniteVolumeJetChart Γ :=
  finiteVolumeJetChartEncode Γ κ ρ s hρ hs (finiteVolumeJetRowsOfDegree Γ n R) (by
    rw [finiteVolumeJetRowsOfDegree_norm Γ κ ρ s hρ hs n R]
    exact ENNReal.ofReal_lt_top)

theorem finiteVolumeJetChartOfDegree_decode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) :
    finiteVolumeJetChartDecode Γ κ ρ s (finiteVolumeJetChartOfDegree Γ κ ρ s hρ hs n R) =
      finiteVolumeJetRowsOfDegree Γ n R := by
  exact finiteVolumeJetChartDecode_encode Γ κ ρ s hρ hs _ _

/-- The exact real chart norm of the signed output row. This statement
is valid with arbitrary complex row coefficients. -/
theorem finiteVolumeJetChartOfDegree_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) :
    ‖finiteVolumeJetChartOfDegree Γ κ ρ s hρ hs n R‖ =
      ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 1) → Q[Γ],
        finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩ * ‖R a x‖ := by
  have h := finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs
    (finiteVolumeJetChartOfDegree Γ κ ρ s hρ hs n R)
  rw [finiteVolumeJetChartOfDegree_decode, finiteVolumeJetRowsOfDegree_norm Γ κ ρ s hρ hs] at h
  have hn : 0 ≤ ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 1) → Q[Γ],
      finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩ * ‖R a x‖ :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun x _ => mul_nonneg
      (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs ⟨n, a, x⟩).le (norm_nonneg _)))
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hn] using
    congrArg ENNReal.toReal h.symm

end TiltedIsing.Impl.RG
