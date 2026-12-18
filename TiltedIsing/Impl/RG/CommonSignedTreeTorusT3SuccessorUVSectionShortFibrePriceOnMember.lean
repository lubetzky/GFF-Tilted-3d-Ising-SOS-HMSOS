-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceInverseCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalCompensatorMass

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Classical ENNReal

/-- Use the common covariance bound in the quantitative price of the selected packing.
The same bound controls the rooted sum and the physical per-fibre comparison. -/
theorem uvSectionS8ShortFibrePrice_and_rootedSum_of_covarianceCaps
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b β : ℝ} {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val) (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    {κ a aRow H ρ η M bRate cInt cGram K p Cd cd C : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hH : F.shapeConstant ≤ H) (hshape : rgTorusShapeNorm d.T ≤ H)
    (hChart : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2) (hρ : 0 < ρ)
    (hη : 0 < η) (hM : 0 ≤ M) (hp : 0 < p) (hCd : 0 < Cd) (hC : 0 ≤ C)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    (hCov : UVSectionS8ShortCovarianceCapsAt d aRow M η) (hRow : a * Real.sqrt (s.val / 2) ≤ aRow)
    {ε : ConditionalRGDegreeParameter} {b' δ Cg Ci' Cg' Cp' : ℝ} (hCi' : 0 ≤ Ci') :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let sc := s.val / 2
    let ext := P.C.externalMass
    let K₀ := 4 * Real.exp 4
    let B := (Fintype.card JetLeg : ℝ) * (ext * 2 + ext + 6 * (ext * (2 * (cInt / s.val)))) +
      (η⁻¹ + (2 / η ^ 2) * M * K₀) * (2 * Fintype.card JetLeg * ext)
    let E := 2 * ∑' z : Pt, Real.exp (-a * Real.sqrt (sc * firstIntegrationLatticeLength z))
    let A := uvSectionS8ShortPressureActivity d K p
    let u := ENNReal.ofReal (p / 16)
    let δ₀ := ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β)
    VacuumPlanarMemberInverseReserves S O M →
    JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      bRate S.s0.val cInt cGram →
    VacuumPlanarMemberScaleCaps ε S.s0.val b' ρ δ cInt Cg Ci' Cg' Cp' →
    ‖S.y‖ ≤ S.s0.val → 6 * Fintype.card JetLeg * cInt * ‖S.y‖ ≤ 1 / 2 →
    6 * a ≤ bRate → 3 * a * Real.sqrt s.val ≤ P.C.externalExponent →
    ρ * Real.sqrt sc * max 1 (2 * Fintype.card JetLeg * ext) ≤ η / K₀ →
    UVSectionS8ShortProjectedActivityCap d η M A →
    (∀ x, (∑' q, if x ∈ torusFirstTreesInputSupport q then
      A q * TiltedIsing.Impl.rootedTreeExpWeight u (torusFirstTreesInputSupport q)
      else 0) ≤ δ₀) →
    4 * (ENNReal.ofReal (8 * K₀ * M) * δ₀ / u) ≤ (2 : ℝ≥0∞)⁻¹ →
    ∃ price : ∀ k, UVSmallTupleCarrier F d.T k → ℝ≥0∞, UVSectionS8ShortFibrePrice d κ ρ price ∧
      (∑' k, ∑' z, price k z) ≤
        ENNReal.ofReal ((2 * (max 0 B / sc ^ 2 * (2 * C * E))) * coefficientRgMovingScale Cd cd β *
          Real.exp (-(a / (2 * Real.sqrt (24 * H))) * Real.sqrt (d.T.scale * sc)) / 2) := by
  classical
  intro O S sc ext K₀ B E A u δ₀ hInv hShell hCaps hy hSmall hRate hExt hθ hProjected hRoot hHalf
  obtain ⟨hSpec, hRest, hRows, U, V, hU, hV, hPlane⟩ := hCov
  have hsc : 0 ≤ sc := (half_pos s.property).le
  have hRow₀ : 0 ≤ aRow := (mul_nonneg ha.le (Real.sqrt_nonneg _)).trans hRow
  have hPlain := hRows 0 hRow₀
  simp only [firstIntegrationSpatialWeight, zero_mul, Real.exp_zero, one_mul] at hPlain
  have hWeighted := hRows (a * Real.sqrt sc) hRow
  have hS : S.s0.val = s.val := rfl
  have hsc₁ : sc ≤ 1 := by
    have hs := hCaps.scale
    rw [hS] at hs
    dsimp [sc]
    linarith
  have hComp (f : Fin 2) (m : Option (Fin 2)) : ‖lastMode_compensatingJetCoefficient S f m‖ ≤ 6 := by
    refine (Finset.single_le_sum (f := fun j : Fin 2 × Option (Fin 2) =>
      ‖lastMode_compensatingJetCoefficient S j.1 j.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (f, m))).trans ((uvPrincipalCompensatorCoefficient_mass_le S hCaps.scale).trans ?_)
    linarith [hy.trans hCaps.scale]
  have hRate' : (a + a) * Real.sqrt sc ≤ bRate * Real.sqrt (S.s0.val / 2) := by
    rw [hS]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hGap : ∃ a', 0 ≤ a' ∧ a' ≤ P.C.externalExponent ∧
      2 * a' ≤ bRate * Real.sqrt S.s0.val ∧ 2 * a * Real.sqrt sc < a' := by
    refine ⟨3 * a * Real.sqrt s.val, by positivity, hExt, ?_, ?_⟩
    · rw [hS, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    · calc
        _ ≤ 2 * a * Real.sqrt s.val := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by dsimp [sc]; linarith [s.property])) (by positivity)
        _ < _ := mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr s.property)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  obtain ⟨pin, hPrice, hSum⟩ :=
    uvSectionS8ShortFibrePrice_and_rootedSum_of_projectedActivityCap d hr hSupport floorRate hShapeCap hcap
      hκ ha hH hshape hChart hρ hη hM (sq_nonneg (η / 4))
      (by rw [Real.sqrt_sq (by positivity : 0 ≤ η / 4)]) hM (by norm_num : 0 ≤ (6 : ℝ)) hsc₁
      hy₀ hy₁ hy₂ hCi' U V hU hV hp hCd hC hH hProjected hInv hShell hCaps hComp hPlane hSpec hRest
      hPlain.1 hPlain.2 hWeighted.1 hWeighted.2 hy hSmall (by rw [hS]; exact half_le_self s.property.le)
      hRate' hGap hθ (div_mul_cancel₀ η hK₀.ne').le hRoot hHalf
  exact ⟨_, hPrice, hSum⟩

end TiltedIsing.Impl.RG.Packet3
