-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedCovarianceFourier
import Mathlib.Tactic

/-! # The spectral mass input on the selected long-native datum -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

/-- The selected physical frame and its member produce the same fast setup as the 
member and the tuned source parameter. -/
theorem uvSectionLongNativeFrameSetup_eq_packetSource
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) :
    sourceFastSetup d.frame.family d.frame.member = sourceFastSetup (P.fast d.i) d.y := by
  generalize hfr : d.frame = frame
  have hFrameFamily : frame.family = P.fast d.i := by
    cases hfr
    exact d.hFrameFamily
  have hFrameMember : Eq.mp
      (congrArg (fun z : DressedDispersionSourceFastFamily =>
        DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) hFrameFamily |>.trans
        (congrArg₂ DressedSourceParameter d.hScale d.hStar)) frame.member = d.y := by
    cases hfr
    exact d.hFrameMember
  cases frame with
  | mk family member discarded order J q scale hscale =>
    change family = P.fast d.i at hFrameFamily
    subst family
    have hScale' : (P.fast d.i).s₀.val = s.val := by
      simpa only [DressedDispersionSourceFastFamily.toSmall] using d.hScale
    have hStar' : (P.fast d.i).bStar = b := by
      simpa only [DressedDispersionSourceFastFamily.toSmall] using d.hStar
    let e := congrArg₂ DressedSourceParameter hScale' hStar'
    have hMember' : Eq.mp e member = d.y := by
      simpa only [e, hScale', hStar', DressedDispersionSourceFastFamily.toSmall]
        using hFrameMember
    cases hScale'
    cases hStar'
    change member = d.y at hMember'
    change sourceFastSetup (P.fast d.i) member = sourceFastSetup (P.fast d.i) d.y
    rw [hMember']

/-- The selected native chart cap gives a uniform pointwise bound for the physical fast sample
on the joint datum. This is the spectral input used at `z = 1` by the all-orders Markov estimate. -/
theorem uvSectionLongNativeFastSample_sup_of_chartCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (hCaps : UVSectionLongNativeChartCaps d) :
    ∃ M : ℝ, 0 < M ∧ ∀ η : AddChar
      (HexCoord ⧸ torusFirstStepModePeriodLattice d.T) ℂ,
      ‖uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1 η‖ ≤ M := by
  let hNative := physicalTorusUVNativeBudgets_of_supportBound support d.hSupport
  let capNative := Classical.choose hNative
  obtain ⟨I, E₀, hI, hE₀, hNativeFor⟩ := (Classical.choose_spec hNative).2
  obtain ⟨M, G₀, hM, hG₀, hNativeAt⟩ := hNativeFor P.C s hCaps.1
  have hFrameChart := uvSectionLongNativeFrameChart_of_binding P d.i d.G
    (P.O d.i d.y) d.y d.frame d.hFrameFamily d.hScale d.hStar d.hFrameMember
  have hfastChart : (P.fast d.i).source.chart = kasteleynFamilyChart (P.K d.i).weights := by
    simpa only [P.weight_eq d.i] using
      (show (P.fast d.i).source.chart = kasteleynFamilyChart d.i.val from rfl)
  have hfastSupport : firstStepFamilyMovingSupportConstant (P.fast d.i).source = support := by
    change firstStepFamilyMovingSupportConstant
      (kasteleynDressedDispersionSourceWith d.i.val (P.Wt d.i)) = support
    exact P.support_eq d.i
  have hNativeData := hNativeAt (P.K d.i).weights (P.fast d.i) d.y
    (P.O d.i d.y) (P.K d.i) hfastChart hfastSupport.le (by rfl)
    (P.chart d.i d.y) (P.covariance_eq d.i d.y)
  have hsetup := uvSectionLongNativeFrameSetup_eq_packetSource d
  refine ⟨M, hM, ?_⟩
  intro η
  rw [TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor.uvTaggedNativeFastSample_one
    d.G d.frame (P.O d.i d.y) hFrameChart η]
  rw [hsetup]
  exact (hNativeData.2.2.2.2 0).1
    (torusFirstStepActualModeMomentum d.G.twist η)

/-- The selected native chart caps give the normalized spectral-mass premise of the all-orders
Markov estimate at the physical compensator value. The normalization uses the character/site
quotient cardinality identity. -/
theorem uvSectionLongNativeFastSample_spectralMass_of_chartCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (hCaps : UVSectionLongNativeChartCaps d) :
    ∃ M : ℝ, 0 < M ∧
      let V := (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℝ)
      let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice d.T) ℂ
      let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
      V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M := by
  obtain ⟨M, hM, hpoint⟩ := uvSectionLongNativeFastSample_sup_of_chartCaps d hCaps
  refine ⟨M, hM, ?_⟩
  dsimp only
  let V := (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℝ)
  let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice d.T) ℂ
  let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
  have hcard : Fintype.card χs = Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) := by
    dsimp only [χs]
    rw [AddChar.card_eq]
    exact Fintype.card_congr (torusFirstStepModeQuotientEquiv d.T).symm
  have hV : 0 < V := by
    dsimp only [V]
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ χ : χs, ‖symbol χ‖) ≤ (Fintype.card χs : ℝ) * M := by
    calc
      _ ≤ ∑ _χ : χs, M := Finset.sum_le_sum fun χ _ => hpoint χ
      _ = (Fintype.card χs : ℝ) * M := by simp
  change V⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M
  calc
    _ ≤ V⁻¹ * ((Fintype.card χs : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hV.le)
    _ = M := by
      rw [hcard]
      dsimp only [V]
      field_simp [hV.ne']

end TiltedIsing.Impl.RG.Packet3
