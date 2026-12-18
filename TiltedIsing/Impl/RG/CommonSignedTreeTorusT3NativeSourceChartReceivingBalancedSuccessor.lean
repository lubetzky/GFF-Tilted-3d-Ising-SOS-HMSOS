-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingBalance
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell

/-! # Balanced rows of the centered physical successor -/

public section

namespace TiltedIsing.Impl.RG

open Classical Transfer

/-- The actual centered receiving chart, with the physical unit pairing
and signed permutation average, has balanced decoded rows. Its formula
is the receiving chart in the regular-moment successor theorem. -/
theorem sourcedBBFGridReceiving_alternating_decode_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ} (cap : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → (ℤ × ℤ) ⧸ Γ)
    (κ ρ s cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (f : Fin 2 → (ℝ × ℝ) → ℂ) (b : FiniteVolumeJetChart Γ) (u : SourcedJetChart Γ)
    (hb : WitnessGridChartBalanced b)
    (hu : ∀ k (a : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, u ⟨k, a, x⟩ = 0) :
    let g := finiteVolumeJetBBFUnitPairing Γ τ f s (cg * s)
    let orders (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ cap τ e κ ρ s cg hρ hs ζ g
        (fun i => if a i then .sourced m e u else .bulk b)
    Summable orders →
    let v := sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs) (∑' r, orders r)
    ∀ n α x, ¬ InfraredBalancedLabels (fun j => (α j).1) →
      sourcedJetChartDecode Γ e 2 κ ρ (s / 2) v n α x = 0 := by
  intro g orders hOrders v n α x hα
  apply sourcedJetChartAlternating_decode_unbalanced Γ e 2 κ ρ (s / 2) hρ (half_pos hs)
    _ ?_ α x hα
  intro a y ha
  have hg (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ)) (hn : g l r ≠ 0) :
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge r.1 = 0 := by
    simp only [g, finiteVolumeJetBBFUnitPairing] at hn
    split at hn
    · rename_i h
      simp [jetKernelOneStepColorCharge, h.1, h.2.1]
    · contradiction
  simpa only [map_zero, sub_zero] using
    sourcedBBFGridOrderChart_centered_tsum_sub_halfCarry_decode_unbalanced Γ
      (cap := cap) τ e κ ρ s cg hκ hρ hs ζ g hg b u 0 hb hu a y ha
      (by simp [sourcedJetChartDecode]) hOrders

end TiltedIsing.Impl.RG
