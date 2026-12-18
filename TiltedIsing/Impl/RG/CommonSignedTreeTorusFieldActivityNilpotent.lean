-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldActivityCentering
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Finite logarithms of normalized exterior activity series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries
open scoped FirstSourceGaussianBanach

/-- The filtration of the exterior algebra still bounds nilpotence
after adjoining the formal activity variable, coefficient by
coefficient. -/
theorem physicalActivity_pow_eq_zero_of_zeroAugmentation
    {d : ℕ} (f : PowerSeries (Algebra d))
    (h : ∀ n, ExteriorAlgebra.algebraMapInv (PowerSeries.coeff n f) = 0) :
    f^(Module.finrank ℂ (GeneratorSpace d)+1) = 0 := by
  let F := Reference.ExteriorNilpotent.augmentationFiltration ℂ (GeneratorSpace d)
  have hf (r n : ℕ) : PowerSeries.coeff n (f^r) ∈ F r := by
    induction r generalizing n with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]
      split
      · exact Reference.ExteriorNilpotent.one_mem_augmentationFiltration_zero
      · exact Submodule.zero_mem _
    | succ r ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      apply Submodule.sum_mem _
      intro a _
      exact Reference.ExteriorNilpotent.augmentationFiltration_mul_le r 1
        (Submodule.mul_mem_mul (ih a.1) (Reference.ExteriorNilpotent.mem_augmentationFiltration_one (h a.2)))
  ext n
  have hn := hf (Module.finrank ℂ (GeneratorSpace d)+1) n
  change PowerSeries.coeff n _ ∈ Reference.ExteriorNilpotent.augmentationFiltration ℂ (GeneratorSpace d) _ at hn
  rw [Reference.ExteriorNilpotent.augmentationFiltration_eq_bot (by omega), Submodule.mem_bot] at hn
  simpa only [map_zero] using hn

/-- The log of an absolutely summable normalized exterior moment has
finite degree in its centered part. -/
theorem physicalActivity_logNormMass_le_of_nilpotent
    {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : PowerSeries B) (h₀ : PowerSeries.coeff 0 f = 1) (d : ℕ)
    (hNil : (f-1)^(d+1) = 0) (hNorm : Summable (fun n => ‖PowerSeries.coeff n (f-1)‖)) :
    let h := fun n => ‖firstSourceOrdinaryLogCoefficient f n‖
    Summable h ∧ (∑' n, h n) ≤ ∑ r ∈ Finset.range (d+1),
        ‖(((-1 : ℂ)^(r-1))/(r : ℂ))‖ * (∑' n, ‖PowerSeries.coeff n (f-1)‖)^r := by
  intro h
  let π (r : ℕ) := (((-1 : ℂ)^(r-1))/(r : ℂ))
  let g r n := ‖π r‖ * ‖PowerSeries.coeff n ((f-1)^r)‖
  have hg (r : ℕ) : Summable (g r) := ((firstSourceBanachSeries_pow _ hNorm r).1.mul_left _)
  have hRow (n : ℕ) :
      firstSourceOrdinaryLogCoefficient f n =
        ∑ r ∈ Finset.range (d+1), π r • PowerSeries.coeff n ((f-1)^r) := by
    unfold firstSourceOrdinaryLogCoefficient
    have hInner : ∀ r ∈ (Finset.range (n+1)).erase 0, r ∉ Finset.range (d+1) →
        π r • PowerSeries.coeff n ((f-1)^r) = 0 := by
      intro r hr hn
      have h : d+1 ≤ r := Nat.le_of_not_gt (mt Finset.mem_range.mpr hn)
      rw [pow_eq_zero_of_le h hNil, map_zero, smul_zero]
    have hOuter : ∀ r ∈ Finset.range (d+1), r ∉ (Finset.range (n+1)).erase 0 →
        π r • PowerSeries.coeff n ((f-1)^r) = 0 := by
      intro r hr hn
      by_cases h : r = 0
      · subst r
        simp [π]
      have hnr : n < r := by simp [Finset.mem_erase, Finset.mem_range, h] at hn; omega
      rw [firstSource_normalized_high_power f h₀ n r hnr, smul_zero]
    exact Finset.sum_congr_of_eq_on_inter hInner hOuter (fun _ _ _ => rfl)
  have hle (n : ℕ) : h n ≤ ∑ r ∈ Finset.range (d+1), g r n := by
    change ‖firstSourceOrdinaryLogCoefficient f n‖ ≤ _
    rw [hRow]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    exact (norm_smul (π r) (PowerSeries.coeff n ((f-1)^r))).le
  have hsum := summable_sum (s := Finset.range (d+1)) (fun r _ => hg r)
  have hh := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hh, (hh.tsum_le_tsum hle hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun r _ => hg r)]
  apply Finset.sum_le_sum
  intro r _
  rw [show (∑' n, g r n) = ‖π r‖ * (∑' n, ‖PowerSeries.coeff n ((f-1)^r)‖) from tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (firstSourceBanachSeries_pow_norm_le _ hNorm r) (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3

