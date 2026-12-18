-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
import Mathlib.Tactic

/-! # Field units of the pinned positive-degree UV defect -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter

/-- In pinned exterior degree `n + 2` the UV chart weight includes the
ordered factorial. Multiplying by the factorial and `s²` gives the
ordinary degree weight, one scale per jet derivative and the same
spatial reserve on the first-leg-pinned coordinate. -/
theorem physicalT3_uvChartWeight_mul_factorial_scale_sq
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ : ℝ) {s : ℝ} (hs : 0 < s) (i : FiniteVolumeJetIndex Γ) :
    s ^ 2 * ((i.1 + 2).factorial : ℝ) * finiteVolumeJetChartWeight Γ κ ρ s i =
      (ρ * Real.sqrt s) ^ (i.1 + 2) * (s ^ jetWordOrder i.2.1 *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)))) := by
  have hfac : ((i.1 + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [finiteVolumeJetChartWeight, mul_pow, Real.sqrt_eq_rpow s, ← Real.rpow_mul_natCast hs.le,
    show (1 / 2 : ℝ) * (i.1 + 2 : ℕ) = (i.1 + 2 : ℝ) / 2 by push_cast; ring,
    Real.rpow_sub hs, Real.rpow_two]
  field_simp [hfac, hs.ne']

/-- A joint finite-subsums bound for the signed torus-minus-plane UV
coefficient in the ordinary child units gives the receiving-window bound
before augmentation. The same signed difference is used on both sides.
The first exterior leg is pinned in `FiniteVolumeJetIndex`, and the sum
includes both the connected order and that spatial coordinate. -/
theorem physicalT3_uvReceivingWindow_chartMass_le_of_childUnits
    {L : Type*} (l : Filter L) (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ : ℝ) {s : ℝ} (hs : 0 < s)
    (N Buv δ rate : ℝ) (torus plane : L → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (h : ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in l,
      ∑ p ∈ I, ((ρ * Real.sqrt s) ^ (p.2.1 + 2) *
        (s ^ jetWordOrder p.2.2.1 * Real.exp
          (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 p.2.2.2)))) /
        ((p.2.1 + 2).factorial : ℝ)) * ‖torus t p.1 p.2 - plane t p.1 p.2‖ ≤
          s ^ 2 * (Buv * δ * Real.exp (-rate * Real.sqrt (N * s)))) :
    ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∀ᶠ t in l,
      ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ s p.2 * ‖torus t p.1 p.2 - plane t p.1 p.2‖ ≤
        Buv * δ * Real.exp (-rate * Real.sqrt (N * s)) := by
  intro I
  filter_upwards [h I] with t ht
  apply le_of_mul_le_mul_left ?_ (show 0 < s ^ 2 from pow_pos hs 2)
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun p _ => ?_))) ht
  rw [← mul_assoc]
  congr 1
  symm
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
    ((p.2.1 + 2).factorial : ℝ) ≠ 0)).2
  rw [← physicalT3_uvChartWeight_mul_factorial_scale_sq Γ κ ρ hs]
  ring

end TiltedIsing.Impl.RG.Packet3
