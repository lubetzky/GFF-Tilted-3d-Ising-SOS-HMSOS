-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalizedShell
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCreationPrefix
import Mathlib.Tactic

/-! # Initial Taylor decomposition of the outgoing sampled insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Split any balanced outgoing sampled representative
at the exact nonzero cutoff, including the carried bilinears of the
incoming endpoint. The local jet and the irrelevant representative are
bounded in source-jet units by the incoming-spatial mass. The constants
precede the chart, torus, twist, anchor and marked coefficients. -/
theorem witnessEndpoint_sampledOutgoingSplit_le :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∀ (D : AdaptedInfraredCutoffData) (k : ℕ)
        (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      ∃ lift : Q[Γ] → ℤ × ℤ,
        (∀ p, (lift p : Q[Γ]) = p) ∧
        (∀ p, ‖rgIntegerDisplacement (lift p)‖ = finiteVolumeJetDistance Γ p) ∧
        ∀ {d : ℕ}, 0 < d → ∀ (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
          (anchor : Q[Γ]) (ρ : ℝ), 0 ≤ ρ →
          let I := FiniteVolumeBBFSiteWordIndex Γ d
          let row (i : I) := finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
          let s := infraredScale D.shell
          let active := coefficientRgRetainedCutoffModes D (k + 1)
            (finiteVolumeBBFGridMomentum Γ τ ∘ grid)
          let ψ (α : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
            finiteVolumeActiveModeProjection active (finiteVolumeBBFGridField Γ grid α χ)
          let node (i : I) := ((finiteVolumeBBFSiteWord i).map (fun l =>
            ExteriorAlgebra.ι ℂ (finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2))).prod
          let mass (a : I → ℂ) := s (k + 1) * ∑ i,
            witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s (k + 1)) anchor (i.1.val + 2)
              (row i) * ‖a i‖
          let incomingSpatialMass (a : I → ℂ) := s (k + 1) * ∑ i,
            witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s k) anchor (i.1.val + 2)
              (row i) * ‖a i‖
          ∀ m : I → ℂ, (∀ i, m i ≠ 0 → InfraredBalancedLabels i.2.1) →
          let L := witnessEndpointSampledLocalJet Γ τ anchor (fun i l => lift ((row i l).2 - anchor)) m
          ∃ R : I → ℂ,
            (∑ i, m i • node i) = (∑ i, L i • node i) + ∑ i, R i • node i ∧
            (∀ i, R i ≠ 0 → InfraredBalancedLabels i.2.1 ∧ ¬ witnessEndpointSampledIsQuadraticJet i) ∧
            mass L ≤ incomingSpatialMass m ∧
            mass R ≤ (1 + 64 * B * (128 / κ ^ 2)) * incomingSpatialMass m := by
  obtain ⟨B, c, hB, hc, hTaylor⟩ := witnessEndpoint_sampledTaylorRemainder_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro κ hκ hκc D k Γ _ τ hτ
  obtain ⟨lift, hlift, hdist, hSplit⟩ := hTaylor κ hκ hκc D k Γ τ hτ
  refine ⟨lift, hlift, hdist, ?_⟩
  intro d hd grid anchor ρ hρ I row s active ψ node mass incomingSpatialMass m hm L
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨R, hEq, hGood, hR⟩ := hSplit anchor hd ψ
    (witnessEndpoint_sampledActiveGridField_mem_lowRegion D (k + 1) Γ τ grid) m ρ hρ hm
  refine ⟨R, hEq, hGood, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (hs (k + 1)).le
    refine (witnessEndpoint_sampledLocalJet_mass_le Γ τ hτ anchor κ ρ (s (k + 1))
      hκ.le (fun i l => lift ((row i l).2 - anchor)) m).trans ?_
    rw [show s (k + 1) = s k / 2 from infraredScale_succ D.shell k]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (witnessEndpoint_sampledAnchorWeight_half_le_preSpatial Γ κ ρ (s k) hκ.le
        (hs k) anchor (row i)) (norm_nonneg _)
  · calc
      _ ≤ s (k + 1) * ((1 + 64 * B * (128 / κ ^ 2)) * (∑ i : I,
          witnessEndpointSampledRetainedPreSpatialWeight Γ κ ρ (s k) anchor (i.1.val + 2)
            (row i) * ‖m i‖)) := mul_le_mul_of_nonneg_left hR (hs (k + 1)).le
      _ = _ := by dsimp only [incomingSpatialMass]; ring

end TiltedIsing.Impl.Transfer
