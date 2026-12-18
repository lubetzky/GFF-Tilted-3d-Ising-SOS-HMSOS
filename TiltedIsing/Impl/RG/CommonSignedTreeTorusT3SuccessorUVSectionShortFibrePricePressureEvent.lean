-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceFatLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceRootedBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale

/-! # Short pressure bounds on a common temperature event -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal

/-- The selected packing prices the projected patches on the same
temperature event as the moving-scale rooted bound and branching margin. -/
theorem uvSectionS8Short_pressureBounds_eventually_of_anchoredPacking
    (F : TemperatureIndexedFamily (ℝ × ℝ)) {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    {η M p δ L Cd cd : ℝ} (hη : 0 < η) (hp : 0 < p) (hL : 0 ≤ L)
    (hCd : 0 < Cd) (hcd : 0 < cd) (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3 * p / 32) * F.c₀)
    (hPressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (packing : UVSectionS8ShortAnchoredPacking W P.packingSize P.packing δ) :
    let H := 1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
    let K := Real.exp (5 * η) * H
    5 * η + δ * (1 + Real.log H) < p / 2 →
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      let δ₀ := ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β)
      let u := ENNReal.ofReal (p / 16)
      4 * (ENNReal.ofReal (8 * (4 * Real.exp 4) * L) * δ₀ / u) ≤ (2 : ℝ≥0∞)⁻¹ ∧
      ∀ d : UVSectionS8PhysicalDatum (F.slice β) P β,
        N ≤ d.T.scale → d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
        let A := uvSectionS8ShortPressureActivity d K p
        UVSectionS8ShortProjectedActivityCap d η M A ∧
          ∀ x, (∑' q, if x ∈ torusFirstTreesInputSupport q then
            A q * TiltedIsing.Impl.rootedTreeExpWeight u (torusFirstTreesInputSupport q)
            else 0) ≤ δ₀ := by
  intro H K hmargin
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hH
  obtain ⟨C, N, hC, hroot⟩ :=
    uvSectionS8ShortPressureActivity_rootedCap F W hK hp hCd hcdt hcdf
  have hPatch := uvSectionS8Short_projectedActivityCap_eventually_of_anchoredPacking
    F P hη hPressure packing hmargin
  have hHalf := uvPrincipal_rootedActivity_denominator_eventually
    (Cd := Cd) (C := C) hcd (div_pos hp (by norm_num) : 0 < p / 16)
    (show 0 ≤ 8 * (4 * Real.exp 4) * L by positivity)
  refine ⟨C, N, hC, ?_⟩
  filter_upwards [hroot, hPatch, hHalf] with β hroot hPatch hHalf
  exact ⟨hHalf _ _ le_rfl le_rfl, fun d hN hy₀ hy₁ hy₂ =>
    ⟨hPatch d hy₀ hy₁ hy₂, hroot d hN⟩⟩

end TiltedIsing.Impl.RG.Packet3
