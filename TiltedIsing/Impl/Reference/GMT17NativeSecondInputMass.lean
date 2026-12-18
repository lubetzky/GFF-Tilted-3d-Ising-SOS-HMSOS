-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopOutputMass
public import TiltedIsing.Impl.Reference.GMT17NativePairMass
public import TiltedIsing.Impl.Reference.GMT17NativeKineticActivity
public import TiltedIsing.Impl.Reference.GMT17NativeChargedRescaleMass
import Mathlib.Tactic

/-! # The actual prepared input of the second native shell

The first generated potential is carried with all degrees, subtracting
its generated kinetic jet and paying for its field normalization by
a fixed enlargement of the degree reserve.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock Filter
open scoped ENNReal

private theorem norm_one_add_inv_le_two {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 + z)⁻¹‖ ≤ 2 := by
  have h := norm_sub_norm_le (1 : ℂ) (-z)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h
  rw [norm_inv]
  exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)

private theorem prepared_native_mass_le_of_kinetic (n : ℕ) (V : Alg (pairCount n))
    {R : ℝ} (hR : 1 ≤ R) (g : Fin (2 * (2 * pairCount n)))
    (hz : ‖ratio n V‖ ≤ 1 / 2)
    (hkin : kineticPotential n V = sourceMasslessKineticAction n (ratio n V)) :
    rootedSpatialMass (nativeGeneratorPosition n) g R
      (nativeChargedInput n (preparedPotential n V)) ≤
      rootedSpatialMass (nativeGeneratorPosition n) g (2 * R) (nativeChargedInput n V) +
        128 * (2 * R) ^ 2 * ‖ratio n V‖ := by
  let F := nativeChargedInput n
  let p := nativeGeneratorPosition n
  let z := ratio n V
  have hc : ‖(1 + z)⁻¹‖ ≤ 2 := norm_one_add_inv_le_two hz
  have hR₂ : 1 ≤ 2 * R := by linarith
  have hs := nativeChargedInput_rescale_mass_le n (zero_le_one.trans hR) hc g
    (V - kineticPotential n V)
  have hsub : F (V - kineticPotential n V) = F V - F (sourceMasslessKineticAction n z) := by
    rw [hkin, map_sub]
  have hk := sourceMasslessKineticAction_charged_mass_le n z hR₂ g
  unfold preparedPotential
  calc
    _ ≤ rootedSpatialMass p g (2 * R) (F (V - kineticPotential n V)) := hs
    _ ≤ rootedSpatialMass p g (2 * R) (F V) +
        rootedSpatialMass p g (2 * R) (F (sourceMasslessKineticAction n z)) := by
      rw [hsub]
      exact rootedSpatialMass_sub_le p g (zero_le_one.trans hR₂) _ _
    _ ≤ _ := add_le_add le_rfl hk

/-- At the second shell the actual prepared potential obeys the pinned
bound on one period-independent coupling interval. -/
theorem secondPrepared_charged_mass {R : ℝ} (hR : 1 ≤ R) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      scalarPart (shellIntegral n 0 (barePotential n v)) ≠ 0 ∧
      ‖ratio n (finitePotential n v 1)‖ ≤ 1 / 2 ∧
      ∀ g : Fin (2 * (2 * pairCount n)),
        rootedSpatialMass (nativeGeneratorPosition n) g R
          (nativeChargedInput n (preparedPotential n (finitePotential n v 1))) ≤ B * |v| := by
  obtain ⟨B, r₁, hB, hr₁, hmass⟩ := topOutput_charged_mass (R := 2 * R) (by linarith)
  obtain ⟨A, r₀, hA, hr₀, hratio⟩ := topVacuum_and_firstRatio_linear
  obtain ⟨r₂, hr₂, hcompact⟩ := topVacuum_and_firstRatio (ρ := 1 / 2) (by norm_num)
  refine ⟨B + 128 * (2 * R) ^ 2 * A, min (min r₀ r₁) r₂, by positivity,
    lt_min (lt_min hr₀ hr₁) hr₂, ?_⟩
  intro v hv
  have hv₀ := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv₁ := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hv₂ := hv.trans_le (min_le_right _ _)
  filter_upwards [hratio v hv₀, hmass v hv₁, hcompact v hv₂] with n hz hm hc
  refine ⟨hz.1, hc.2, fun g => ?_⟩
  have hprep := prepared_native_mass_le_of_kinetic n (finitePotential n v 1) hR g hc.2
    (finitePotential_kineticPotential_eq_source n 1 v)
  refine hprep.trans ?_
  calc
    _ ≤ B * |v| + 128 * (2 * R) ^ 2 * (A * |v|) :=
      add_le_add (hm g) (mul_le_mul_of_nonneg_left hz.2 (by positivity))
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Native
