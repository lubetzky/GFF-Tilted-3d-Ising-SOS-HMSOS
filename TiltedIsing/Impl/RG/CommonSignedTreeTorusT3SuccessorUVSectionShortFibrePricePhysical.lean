-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Matrix Topology ENNReal InnerProductSpace

attribute [local instance] Classical.propDecidable

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

variable {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
  {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
  {P : VacuumPacketOneMember W support s b} {β : ℝ}

/-- The physical permutation comparison and its moving-scale sum use
one pressure activity and one choice of pin on the supplied datum. -/
theorem uvSectionS8ShortFibrePrice_and_rootedSum_of_projectedActivityCap
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) (hSupport : 0 < support)
    (floorRate : {x : ℝ // 0 < x})
    {shape : {x : ℝ // 0 < x}} (hShapeCap : F.shapeConstant ≤ shape.val) (hcap : s.val ≤ (uvSectionS8JointMemberShortCap
      ⟨support, hSupport⟩ shape floorRate).val)
    {κ a H ρ θ η M A₀ L J bRate cInt cGram : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hH : F.shapeConstant ≤ H) (hshape : rgTorusShapeNorm d.T ≤ H)
    (hChart : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2) (hρ : 0 < ρ)
    (hη : 0 < η) (hM₀ : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η / 4)
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hsc : s.val / 2 ≤ 1)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    {ε : ConditionalRGDegreeParameter} {b' δ Cg Ci' Cg' Cp' : ℝ}
    (hCi' : 0 ≤ Ci') {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U V : HexCoord → K) (hU : ∀ x, ‖U x‖ ≤ η / 4) (hV : ∀ x, ‖V x‖ ≤ η / 4)
    {K p Cd cd C : ℝ} (hp : 0 < p) (hCd : 0 < Cd) (hC : 0 ≤ C) (hH₀ : F.shapeConstant ≤ H)
    (hProjected : UVSectionS8ShortProjectedActivityCap d η M (uvSectionS8ShortPressureActivity d K p)) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let sc := s.val / 2
    let ext := P.C.externalMass
    let Aext := 2 * Fintype.card JetLeg * ext
    let K₀ := 4 * Real.exp 4
    let B := (Fintype.card JetLeg : ℝ) * (ext * 2 + ext + J * (ext * (2 * (cInt / S.s0.val)))) +
      (η⁻¹ + (2 / η ^ 2) * L * K₀) * Aext
    let row x := ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member O 0 x‖
    let mass x := firstIntegrationSpatialWeight (a * Real.sqrt sc) x * row x
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup d.frame.family d.frame.member) O 0
    let leg := uvSectionS8ShortSpatialLeg d.T a sc
    let E := 2 * ∑' z : Pt, Real.exp (-a * Real.sqrt (sc * firstIntegrationLatticeLength z))
    let A := uvSectionS8ShortPressureActivity d K p
    let u := p / 16
    let δ₀ := ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β)
    let B₀ := ENNReal.ofReal (B / sc ^ 2 *
      Real.exp (-((a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))))
    let χs := AddChar (HexCoord ⧸ Γ[d.T]) ℂ
    VacuumPlanarMemberInverseReserves S O M →
    JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      bRate S.s0.val cInt cGram →
    VacuumPlanarMemberScaleCaps ε S.s0.val b' ρ δ cInt Cg Ci' Cg' Cp' →
    (∀ f m, ‖lastMode_compensatingJetCoefficient S f m‖ ≤ J) →
    (∀ x y, (∑ l : Fin 3, rgBerezinLiquidEdgeWeight d.i.val l * d.G.twist l *
      physicalVacuumNativeSiteImage d.frame O 0 (x + honeycombOffset l) y 0) =
      (if x = y then 1 else 0) + ⟪U x, V y⟫_ℂ) →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ M →
    ((Fintype.card X[d.T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun q => kasteleynSymbol d.i.val q * symbol q - 1)
      (torusFirstStepActualModeMomentum d.G.twist χ)‖) ≤ A₀ →
    Summable row → (∑' x, row x) ≤ M → Summable mass → (∑' x, mass x) ≤ L →
    ‖S.y‖ ≤ S.s0.val → 6 * Fintype.card JetLeg * cInt * ‖S.y‖ ≤ 1 / 2 →
    sc ≤ S.s0.val → (a + a) * Real.sqrt sc ≤ bRate * Real.sqrt (S.s0.val / 2) →
    (∃ a', 0 ≤ a' ∧ a' ≤ P.C.externalExponent ∧ 2 * a' ≤ bRate * Real.sqrt S.s0.val ∧
      2 * a * Real.sqrt sc < a') →
    ρ * Real.sqrt sc * max 1 Aext ≤ θ →
    θ * K₀ ≤ η →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (torusFirstTreesInputSupport p)
      else 0) ≤ δ₀) →
    4 * (ENNReal.ofReal (8 * K₀ * L) * δ₀ / ENNReal.ofReal u) ≤ (2 : ℝ≥0∞)⁻¹ →
    ∃ pin : ∀ k (z : UVSmallTupleCarrier F d.T k), Fin z.2.val.degree,
      let price k (z : UVSmallTupleCarrier F d.T k) :=
        uvSectionS8ShortPinnedPrice mass (uvShortProjectedActivity η A) leg θ K₀ B₀ z (pin k z)
      UVSectionS8ShortFibrePrice d κ ρ price ∧
        (∑' k, ∑' z, price k z) ≤
          ENNReal.ofReal ((2 * (max 0 B / sc ^ 2 * (2 * C * E))) * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) * Real.sqrt (d.T.scale * sc)) / 2) := by
  intro O S sc ext Aext K₀ B row mass symbol leg E A u δ₀ B₀ χs
    hInv HN hCaps hComp hPlane hSpec hRest hSum hMass hWeighted hWeightedMass
    hy hSmall hScale hRate hGap hTheta hReserve hRoot hHalf
  obtain ⟨pin, hf⟩ := uvSectionS8ShortFibrePrice_of_projectedActivityCap d hr hSupport floorRate hShapeCap hcap
    hκ ha hH hshape hChart hρ hη hM₀ hA₀ hA₀η hL hJ hsc hy₀ hy₁ hy₂ hCi' U V hU hV A hProjected
    hInv HN hCaps hComp hPlane hSpec hRest hSum hMass hWeighted hWeightedMass hy hSmall hScale hRate hGap hTheta
  refine ⟨pin, hf, ?_⟩
  have hθ : 0 ≤ θ := by
    exact (mul_nonneg (mul_nonneg hρ.le (Real.sqrt_nonneg _))
      (zero_le_one.trans (le_max_left _ _))).trans hTheta
  have hK₀ : 1 ≤ K₀ := by
    dsimp [K₀]
    linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
  have hu : 0 < u := div_pos hp (by norm_num)
  have hsc₀ : 0 < sc := half_pos s.property
  have hm₀ : ∀ z, 0 ≤ mass z := fun z => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let G := ENNReal.ofReal K₀ * (2 * ENNReal.ofReal (4 * ∑' z, mass z))
  have hG : G ≤ ENNReal.ofReal (8 * K₀ * L) := by
    unfold G
    rw [show 8 * K₀ * L = K₀ * (2 * (4 * L)) by ring,
      ENNReal.ofReal_mul (zero_le_one.trans hK₀),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hWeightedMass (by norm_num))))
  have hhalf : 4 * (G * δ₀ / ENNReal.ofReal u) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' le_rfl (ENNReal.div_le_div_right (mul_le_mul' hG le_rfl) _)).trans hHalf
  have hLeg := uvSectionS8ShortSpatialLeg_tsum_le d.T ha hsc₀
  have hRoots := uvShortProjectedActivity_rootedCap_of_chartCap A hReserve δ₀ hRoot
  have hD : 0 ≤ coefficientRgMovingScale Cd cd β := by unfold coefficientRgMovingScale; positivity
  have hB₀ : B₀ ≤ ENNReal.ofReal (max 0 B / sc ^ 2 *
      Real.exp (-((a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4))))) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (Real.exp_nonneg _))
  refine (uvSectionS8ShortPinnedPrice_tsum_le_of_rooted mass hm₀ hWeighted _ leg hθ hK₀ hu δ₀ B₀
    hRoots pin).trans ?_
  refine (mul_le_mul' hB₀ (uvPrincipal_rootedActivity_normalize hC hD le_rfl hLeg hhalf)).trans ?_
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (tsum_nonneg fun _ => Real.exp_nonneg _)
  exact uvSectionS8Short_movingScaleBudget_le_of_shape d.hT hH₀ ha.le hsc₀.le (le_max_left _ _)
    (by positivity) hD

end TiltedIsing.Impl.RG.Packet3
