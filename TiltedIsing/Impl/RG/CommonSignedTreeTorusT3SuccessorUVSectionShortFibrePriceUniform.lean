-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceCorrectionCaps

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Classical ENNReal

/-- The per-fibre transfer and the rooted sum hold together with one rate, one
budget, and a torus floor on the fixed member with its selected pressure packing. -/
theorem uvSectionS8ShortFibrePrice_eventually_of_selectedCaps
    (F : TemperatureIndexedFamily (ℝ × ℝ)) {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    (hSupport : 0 < support) (floorRate : {x : ℝ // 0 < x})
    {κ ρ H lo η M p δ a aRow bRate cInt cGram Cd cd Y : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hH : 0 < H) (hη : 0 < η) (hM : 0 ≤ M) (hp : 0 < p)
    (hCd : 0 < Cd) (hcd : 0 < cd) (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3 * p / 32) * F.c₀)
    (hPressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (packing : UVSectionS8ShortAnchoredPacking W P.packingSize P.packing δ)
    (hMargin : 5 * η + δ * (1 + Real.log (1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M))) < p / 2)
    (ha : 0 < a) (hChart : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2) (hRow : a * Real.sqrt (s.val / 2) ≤ aRow)
    (hRate : 6 * a ≤ bRate) (hExt : 3 * a * Real.sqrt s.val ≤ P.C.externalExponent)
    (hcap : s.val ≤ (uvSectionS8JointMemberShortCap ⟨support, hSupport⟩ ⟨H, hH⟩ floorRate).val)
    (hθ : ρ * Real.sqrt (s.val / 2) * max 1 (2 * Fintype.card JetLeg * P.C.externalMass) ≤ η / (4 * Real.exp 4))
    {ε : ConditionalRGDegreeParameter} {δInv Cg Ci' Cg' Cp' : ℝ} (hCi' : 0 ≤ Ci')
    (hCaps : VacuumPlanarMemberScaleCaps ε s.val b ρ δInv cInt Cg Ci' Cg' Cp')
    (hInv : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) z) (P.O i z) M)
    (hAnalytic : ∀ᶠ β : ℝ in atTop, ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      ‖z.val‖ ≤ Y * coefficientRgMovingScale Cd cd β →
      let S := sourceFastSetup (P.fast i) z
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing (P.O i z) (movingNativeCorrectionSymbol (P.O i z)))
        bRate S.s0.val cInt cGram) ∧ ‖S.y‖ ≤ S.s0.val ∧ 6 * Fintype.card JetLeg * cInt * ‖S.y‖ ≤ 1 / 2)
    (hCov : ∀ {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum D P β),
      rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
      d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
      UVSectionS8ShortCovarianceCapsAt d aRow M η) :
    ∃ budget : ℝ, ∃ N : ℕ, 0 < budget ∧ ∀ᶠ β : ℝ in atTop,
      let D := F.slice β
      ∀ d : UVSectionS8PhysicalDatum D P β, N ≤ d.T.scale → d.receivingRadius ≠ 0 →
        ‖d.y.val‖ ≤ Y * coefficientRgMovingScale Cd cd β → D.shapeConstant ≤ H →
        d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
        ∃ price : ∀ k, UVSmallTupleCarrier D d.T k → ℝ≥0∞, UVSectionS8ShortFibrePrice d κ ρ price ∧
          (∑' k, ∑' z, price k z) ≤ ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) * Real.sqrt (d.T.scale * (s.val / 2))) / 2) := by
  classical
  obtain ⟨C, N, hC, hPressureEvent⟩ :=
    uvSectionS8Short_pressureCovarianceBounds_eventually_of_anchoredPacking F P hη hp hM hCd hcd
      hcdt hcdf hPressure packing hCov hMargin
  let ext := P.C.externalMass
  let K₀ := 4 * Real.exp 4
  let B := (Fintype.card JetLeg : ℝ) * (ext * 2 + ext + 6 * (ext * (2 * (cInt / s.val)))) +
    (η⁻¹ + (2 / η ^ 2) * M * K₀) * (2 * Fintype.card JetLeg * ext)
  let E := 2 * ∑' z : Pt, Real.exp (-a * Real.sqrt ((s.val / 2) * firstIntegrationLatticeLength z))
  let G := 2 * (max 0 B / (s.val / 2) ^ 2 * (2 * C * E))
  refine ⟨max 1 G, N, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hPressureEvent, hAnalytic] with β hPressureβ hAnalyticβ
  intro D d hN hr hTuned hShape hy₀ hy₁ hy₂
  have hTorus := (D.bounded_shape d.T d.hT).trans hShape
  obtain ⟨hCov, hProjected, hRoot⟩ := hPressureβ.2 d hN hTorus hy₀ hy₁ hy₂
  obtain ⟨⟨hShell⟩, hy, hSmall⟩ := hAnalyticβ d.i d.y hTuned
  obtain ⟨price, hPrice, hSum⟩ := uvSectionS8ShortFibrePrice_and_rootedSum_of_covarianceCaps
    d hr hSupport floorRate hShape hcap hκ ha hShape hTorus hChart hρ hη hM hp hCd hC.le hy₀ hy₁ hy₂
    hCov hRow hCi' (hInv d.i d.y) hShell hCaps hy hSmall hRate hExt hθ hProjected hRoot hPressureβ.1
  refine ⟨price, hPrice, hSum.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hMove : 0 ≤ coefficientRgMovingScale Cd cd β := by unfold coefficientRgMovingScale; positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 G) hMove)
      (Real.exp_nonneg _)) (by norm_num)

end TiltedIsing.Impl.RG.Packet3
