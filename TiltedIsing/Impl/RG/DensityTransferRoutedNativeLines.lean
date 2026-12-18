-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferRoutedWickLines
public import TiltedIsing.Impl.RG.DensityTransferRoutedShellLimit

/-! # Native area normalization on routed Wick lines -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Finset TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- For a fixed routing and retained momentum packet, each finite-volume
receiving covariance contributes exactly one inverse-area unit and the
corresponding signed shell multiplier. -/
theorem nativeReceivingRoutedCovariance_product_div_area_eq_shellProduct
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    {q : ℕ} (p : Fin q → ℤ × ℤ)
    (hp : ∀ i, p i ∈ irModes (packet7InitialRadius D) L)
    (ω : Fin q → ℤˣ) :
    ∏ i, (nativeReceivingCovariance D g L j
      (irEquiv (packet7InitialRadius D) L (⟨p i, hp i⟩, ω i)) / (L : ℂ)^2) =
      ∏ i, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
        (nativeStepRatio D g j) (ω i) (adaptedMode L (p i)) := by
  refine Finset.prod_congr rfl ?_
  intro i hi
  exact nativeReceivingCovariance_div_area_eq_shellMultiplier D g hL j
    ⟨p i, hp i⟩ (ω i)

/-- A routed line packet has the native normalized covariance product
when every line is retained. If a dependent line is outside the infrared
carrier, its shell multiplier vanishes, matching the omitted product. -/
theorem nativeReceivingRoutedShellProduct_eq_normalizedCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    {q : ℕ} (p : Fin q → ℤ × ℤ) (ω : Fin q → ℤˣ) :
    (if h : ∀ i, p i ∈ irModes (packet7InitialRadius D) L then
      ∏ i, nativeReceivingCovariance D g L j
        (irEquiv (packet7InitialRadius D) L (⟨p i, h i⟩, ω i)) / (L : ℂ)^2
     else 0) =
      ∏ i, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
        (nativeStepRatio D g j) (ω i) (adaptedMode L (p i)) := by
  classical
  by_cases h : ∀ i, p i ∈ irModes (packet7InitialRadius D) L
  · rw [dif_pos h]
    exact nativeReceivingRoutedCovariance_product_div_area_eq_shellProduct
      D g hL j p h ω
  · rw [dif_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hmode : packet7InitialRadius D ≤ planeNorm (adaptedMode L (p i)) :=
      le_planeNorm_of_not_mem_irModes (packet7InitialRadius_pos D) hL hi
    have hzero : (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
        (nativeStepRatio D g j) (ω i) (adaptedMode L (p i)) = 0 :=
      (packet7C3Parameters D).shellMultiplier_eq_zero_of_le
        (packet7InitialRadius D) (packet7InitialRadius_pos D) j
        (nativeStepRatio D g j) (ω i) hmode
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]

end TiltedIsing.Impl.Reference.Packet7R1

end
