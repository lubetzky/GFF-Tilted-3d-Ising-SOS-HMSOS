-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceOnMember

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Classical ENNReal

/-- The pressure price and covariance bounds hold at one fixed torus floor.
The pressure activity uses the spectral and row bound of the same member. -/
theorem uvSectionS8Short_pressureCovarianceBounds_eventually_of_anchoredPacking
    (F : TemperatureIndexedFamily (ℝ × ℝ)) {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    {η M p δ a H lo Cd cd : ℝ} (hη : 0 < η) (hp : 0 < p) (hM : 0 ≤ M)
    (hCd : 0 < Cd) (hcd : 0 < cd) (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3 * p / 32) * F.c₀)
    (hPressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (packing : UVSectionS8ShortAnchoredPacking W P.packingSize P.packing δ)
    (hCov : ∀ {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum D P β),
      rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
      d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
      UVSectionS8ShortCovarianceCapsAt d a M η) :
    let L := 1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
    let K := Real.exp (5 * η) * L
    5 * η + δ * (1 + Real.log L) < p / 2 →
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      let δ₀ := ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β)
      let u := ENNReal.ofReal (p / 16)
      4 * (ENNReal.ofReal (8 * (4 * Real.exp 4) * M) * δ₀ / u) ≤ (2 : ℝ≥0∞)⁻¹ ∧
      ∀ d : UVSectionS8PhysicalDatum (F.slice β) P β, N ≤ d.T.scale → rgTorusShapeNorm d.T ≤ H →
        d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
        let A := uvSectionS8ShortPressureActivity d K p
        UVSectionS8ShortCovarianceCapsAt d a M η ∧ UVSectionS8ShortProjectedActivityCap d η M A ∧
          ∀ x, (∑' q, if x ∈ torusFirstTreesInputSupport q then
            A q * TiltedIsing.Impl.rootedTreeExpWeight u (torusFirstTreesInputSupport q)
            else 0) ≤ δ₀ := by
  intro L K hMargin
  obtain ⟨Nlo, hNlo⟩ := exists_nat_ge (lo / (s.val / 2))
  obtain ⟨C, N, hC, hEvent⟩ := uvSectionS8Short_pressureBounds_eventually_of_anchoredPacking
    F P hη hp hM hCd hcd hcdt hcdf hPressure packing hMargin
  refine ⟨C, max N Nlo, hC, ?_⟩
  filter_upwards [hEvent] with β hEvent
  refine ⟨hEvent.1, ?_⟩
  intro d hN hShape hy₀ hy₁ hy₂
  have hT : lo ≤ (d.T.scale : ℝ) * (s.val / 2) :=
    (div_le_iff₀ (half_pos s.property)).mp (hNlo.trans
      (by exact_mod_cast (le_max_right N Nlo).trans hN))
  exact ⟨hCov d hShape hT hy₀ hy₁ hy₂, hEvent.2 d ((le_max_left N Nlo).trans hN) hy₀ hy₁ hy₂⟩

end TiltedIsing.Impl.RG.Packet3
