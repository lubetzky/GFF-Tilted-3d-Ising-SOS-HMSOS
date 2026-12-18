-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedUnaryScalar
public import TiltedIsing.Impl.RG.WardUnaryScalarResummation
import Mathlib.Tactic

public section

open MeasureTheory PowerSeries
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The actual unary scalar emission pays the proved zeroth-order Gram
reserve and the total positive ordinary-order scalar budget. Only the
scalar coefficient series enters this estimate. -/
theorem wardUnaryScalar_emission_le_of_positiveOrders
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) (hL : 0 < L)
    (hz : ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/2)
    (hT : 0 < (packet7InitialRadius D/2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x : Field D L) (a b : ℝ≥0∞) (ha : a < ⊤) (hb : b < ⊤)
    (hx : RootedWardRepresented D L hT κ ρ j x a)
    (hW : nativeReceivingVacuum D (g : ℂ) L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D (g : ℂ) j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) j L))
    let ζ := (nativeDivisor D (g : ℂ) j)⁻¹
    let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
    let S := markedStepLogSeries (partialWick (nativeReceivingCovariance D (g : ℂ) L j)) X
      (substitute (rescaleEven ζ x))
    scalarPart X = 0 → δ ≤ 1 →
    (∑' r : ℕ, ‖scalarPart (coeff (r+1) S)‖ₑ) ≤ b →
    ‖scalarPart (read D g L false j 0 0 x)‖ₑ ≤ ENNReal.ofReal δ * a + b := by
  intro c P X ζ δ S hX hδ hPos
  let F (r : ℕ) := scalarPart (coeff r S)
  have h₀ : ‖F 0‖ₑ ≤ ENNReal.ofReal δ * a :=
    wardUnaryScalar_zeroOrder_mass_le_of_rootedRepresentation D g j hL hz hT κ ρ hκ hρ x a hx hδ X
  have hSum : (∑' r, ‖F r‖ₑ) ≤ ENNReal.ofReal δ * a + b := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    exact add_le_add h₀ hPos
  have hFin : (∑' r, ‖F r‖ₑ) < ⊤ :=
    hSum.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha, hb⟩)
  have hSumm : Summable (fun r => ‖F r‖) := (Summable.of_enorm hFin.ne).norm
  have hRead : HasSum F (scalarPart (read D g L false j 0 0 x)) :=
    wardUnaryScalar_hasSum_coeff_of_scalarSummable D g L j x hW hX hSumm
  exact (hRead.enorm_le_of_bounded ENNReal.summable.hasSum fun _ => le_rfl).trans hSum

end TiltedIsing.Impl.RG.Weak51.WardMerger
