-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodFiniteVacuum
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularLimit
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # A common annular and finite-vacuum disc -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open GMT20Parameters

/-- Intersect the selected native finite-vacuum radius with the annular
reference radius for the same Ward parameters and profile. -/
theorem packet9_nativeFixedPeriod_commonVacuumAnnularRadius
    (D : AdaptedInfraredCutoffData)
    (hχ : ∀ q, D.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile) :
    ∃ r : ℝ, 0 < r ∧
      r ≤ Classical.choose
        (packet9_nativeFinitePartition_eventually_ne_zero_of_unitCarrierVacuum D hχ P) ∧
      r ≤ Classical.choose (packet9_cancellation_of_fullWardReadout P χ) := by
  let εv := Classical.choose
    (packet9_nativeFinitePartition_eventually_ne_zero_of_unitCarrierVacuum D hχ P)
  let εa := Classical.choose (packet9_cancellation_of_fullWardReadout P χ)
  have hv := Classical.choose_spec
    (packet9_nativeFinitePartition_eventually_ne_zero_of_unitCarrierVacuum D hχ P)
  have ha := Classical.choose_spec (packet9_cancellation_of_fullWardReadout P χ)
  have hvpos : 0 < εv := hv.1
  have hapos : 0 < εa := ha.1
  refine ⟨min εv εa, lt_min hvpos hapos, ?_, ?_⟩
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- A temperature-decaying selected coupling enters any fixed disc below the
selected discriminant floor. The two scale hypotheses are the selected
trajectory's coupling estimate and its native-scale decay estimate. -/
theorem packet9_selectedCoupling_eventually_mem_disc_of_rate
    {B q C d r : ℝ} (hq : 0 < q) (hd : 0 < d) (hr : 0 < r)
    (u scale discriminant : ℝ → ℝ)
    (hCoupling : ∀ β, |u β| ≤ |C| * scale β)
    (hScale : ∀ᶠ β : ℝ in atTop,
      scale β ≤ coefficientRgMovingScale B q β)
    (hDiscriminant : ∀ β, d ≤ discriminant β) :
    ∀ᶠ β : ℝ in atTop,
      ‖(u β : ℂ) / (discriminant β : ℂ)‖ < r := by
  have hRate : Tendsto (fun β : ℝ => |C| * coefficientRgMovingScale B q β)
      atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale, mul_assoc] using
      (firstBulkRate_tendsto_zero (|C| * B) q hq)
  obtain ⟨β₀, hRateEventually⟩ :=
    Filter.eventually_atTop.mp (hRate.eventually_lt_const (mul_pos hd hr))
  filter_upwards [hScale, Filter.eventually_ge_atTop β₀] with β hScaleβ hβ
  have hBudget : |C| * coefficientRgMovingScale B q β < d * r :=
    hRateEventually β hβ
  have hΔpos : 0 < discriminant β :=
    hd.trans_le (hDiscriminant β)
  have hnorm :
      ‖(u β : ℂ) / (discriminant β : ℂ)‖ = |u β| / discriminant β := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hΔpos]
  rw [hnorm]
  apply (div_lt_iff₀ hΔpos).2
  calc
    |u β| ≤ |C| * coefficientRgMovingScale B q β := by
      calc
        |u β| ≤ |C| * scale β := hCoupling β
        _ ≤ |C| * coefficientRgMovingScale B q β :=
          mul_le_mul_of_nonneg_left hScaleβ (abs_nonneg C)
    _ < d * r := hBudget
    _ ≤ discriminant β * r :=
      mul_le_mul_of_nonneg_right (hDiscriminant β) (le_of_lt hr)
    _ = r * discriminant β := mul_comm _ _

/-- The common radius can be chosen before the selected temperature cutoff;
combining it with the selected rate places the canonical coupling in both
the finite-vacuum and annular discs. -/
theorem packet9_selectedCoupling_eventually_mem_commonVacuumAnnularDisc
    (D : AdaptedInfraredCutoffData)
    (hχ : ∀ q, D.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    {B q C d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (u scale discriminant : ℝ → ℝ)
    (hCoupling : ∀ β, |u β| ≤ |C| * scale β)
    (hScale : ∀ᶠ β : ℝ in atTop,
      scale β ≤ coefficientRgMovingScale B q β)
    (hDiscriminant : ∀ β, d ≤ discriminant β) :
    ∃ r : ℝ, 0 < r ∧
      r ≤ Classical.choose
        (packet9_nativeFinitePartition_eventually_ne_zero_of_unitCarrierVacuum D hχ P) ∧
      r ≤ Classical.choose (packet9_cancellation_of_fullWardReadout P χ) ∧
      ∀ᶠ β : ℝ in atTop,
        ‖(u β : ℂ) / (discriminant β : ℂ)‖ < r := by
  obtain ⟨r, hr, hV, hA⟩ := packet9_nativeFixedPeriod_commonVacuumAnnularRadius D hχ P χ
  have hsmall := packet9_selectedCoupling_eventually_mem_disc_of_rate
    hq hd hr u scale discriminant hCoupling hScale hDiscriminant
  exact ⟨r, hr, hV, hA, hsmall⟩

end TiltedIsing.Impl.RG.Weak51
