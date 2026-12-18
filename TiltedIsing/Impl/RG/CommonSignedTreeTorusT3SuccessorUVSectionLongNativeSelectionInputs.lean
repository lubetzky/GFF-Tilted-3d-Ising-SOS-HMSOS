-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSpectralInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeRootMassAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeUniformFamilyMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceLongNativeCaps
import Mathlib.Tactic

/-! # Uniform spectral sample input on the selected member -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
/-- The support-level native chart producer gives one spectral-mass ceiling for every
receiver tuple on the selected S-8 member. The constant is chosen before temperature and seed. -/
theorem uvSectionLongNativeFastSampleMassCap_uniform_of_chartCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W) :
    ∃ Msite : ℝ, 0 < Msite ∧
      ∀ (β : ℝ) (Nseed : ℕ)
        (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
          S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val
          S.amp.val S.cm.val),
        UVSectionLongNativeFastSampleMassCap d Msite := by
  classical
  let hNative := physicalTorusUVNativeBudgets_of_supportBound
    S.support.val S.support.property
  let nativeCap := Classical.choose hNative
  obtain ⟨hNativeCap, I, E₀, hI, hE₀, hNativeFor⟩ := Classical.choose_spec hNative
  have hScale : S.s.val ≤ nativeCap := S.longNativeChartCaps.1
  obtain ⟨Msite, G₀, hMsite, hG₀, hNativeAt⟩ :=
    hNativeFor S.P.C S.s hScale
  refine ⟨Msite, hMsite, ?_⟩
  intro β Nseed d
  let Γ := torusFirstStepModePeriodLattice d.T
  let χs := AddChar (HexCoord ⧸ Γ) ℂ
  let symbol := uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1
  let V := (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℝ)
  have hFrameChart := uvSectionLongNativeFrameChart_of_binding S.P d.i d.G
    (S.P.O d.i d.y) d.y d.frame d.hFrameFamily d.hScale d.hStar d.hFrameMember
  have hfastChart : (S.P.fast d.i).source.chart = kasteleynFamilyChart (S.P.K d.i).weights := by
    simpa only [S.P.weight_eq d.i] using
      (show (S.P.fast d.i).source.chart = kasteleynFamilyChart d.i.val from rfl)
  have hfastSupport : firstStepFamilyMovingSupportConstant (S.P.fast d.i).source = S.support.val :=
    S.P.support_eq d.i
  have hNativeData := hNativeAt (S.P.K d.i).weights (S.P.fast d.i) d.y
    (S.P.O d.i d.y) (S.P.K d.i) hfastChart hfastSupport.le (by rfl)
    (S.P.chart d.i d.y) (S.P.covariance_eq d.i d.y)
  have hsetup := uvSectionLongNativeFrameSetup_eq_packetSource d
  have hPoint : ∀ η : AddChar (HexCoord ⧸ Γ) ℂ, ‖symbol η‖ ≤ Msite := by
    intro η
    change ‖uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 η‖ ≤ Msite
    rw [uvTaggedNativeFastSample_one d.G d.frame (S.P.O d.i d.y) hFrameChart η]
    rw [hsetup]
    exact (hNativeData.2.2.2.2 0).1 (torusFirstStepActualModeMomentum d.G.twist η)
  have hcard : Fintype.card χs =
      Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) := by
    dsimp only [χs, Γ]
    rw [AddChar.card_eq]
    exact Fintype.card_congr (torusFirstStepModeQuotientEquiv d.T).symm
  have hV : 0 < V := by
    change 0 < (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℝ)
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ η : χs, ‖symbol η‖) ≤ (Fintype.card χs : ℝ) * Msite := by
    calc
      _ ≤ ∑ _η : χs, Msite := Finset.sum_le_sum fun η _ => hPoint η
      _ = (Fintype.card χs : ℝ) * Msite := by simp
  change 0 ≤ Msite ∧ V⁻¹ * (∑ η : χs, ‖symbol η‖) ≤ Msite
  refine ⟨hMsite.le, ?_⟩
  calc
    _ ≤ V⁻¹ * ((Fintype.card χs : ℝ) * Msite) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hV.le)
    _ = Msite := by
      rw [hcard]
      dsimp only [V]
      field_simp [hV.ne']

/-- The selected diagonal-cap contract with its extension bound fixed explicitly. -/
def S8SelectedLongNativeCapsDiagonalAt
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure extBound : ℝ) : Prop :=
  ∃ M κline Ci Cg c₁ : ℝ,
    0 < extBound ∧ S.P.C.externalMass ≤ extBound ∧
    pressure / 16 + 2 * ((S.ρ * Real.sqrt (S.s.val / 2) * (4 * extBound)) *
      (4 * Real.exp 4)) + 2 * (pressure / 32) ≤ pressure / 4 ∧
    0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < c₁ ∧ Ci ≤ c₁ ∧
    S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
    Real.rpow 2 (1 / 4 : ℝ) * (8 * Real.sqrt 3 * S.H.val * S.κ.val) ≤ κline ∧
    κline ≤ S.floorRate.val ∧
    ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
      (∀ (T : RGTorusShape) (twist : Fin 3 → ℂ),
        uvExternalL1 T (S.P.cut i) twist *
          uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val)
            (12 * S.b * S.s.val) ≤ 4 * extBound) ∧
      VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z)
        (S.P.O i z) M ∧
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (S.P.O i z) (vacuumPlanarSectionDiagonal (S.P.O i z) 0))
        κline S.s.val Ci Cg) ∧
      Summable (fun x : ℤ × ℤ =>
        firstIntegrationSpatialWeight ((κline / Real.sqrt (Real.sqrt 2)) *
          Real.sqrt (S.s.val / 2)) x *
          ‖dressedSourceFastSpatialMatrixElement (S.P.fast i) z x‖) ∧
      ‖(sourceFastSetup (S.P.fast i) z).y‖ ≤ S.s.val ∧
      4 * (Ci * 4 ^ jetMaxOrder) * S.s.val ≤ 1 / 2

/-- The guarded selection's native caps and site/stencil budgets assemble the uniform family-mass
input. Its weighted-leg rate is read directly at the selector's fixed planar shell rate. -/
theorem uvSectionLongNativeFamilyMassInputs_of_selectedContracts_withExtBound
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x}) (N : ℕ)
    (lo : ℝ) (hlo : 0 < lo)
    (hReceiver : S8SelectedReceiverGuards S pressure)
    (hSelected : S8SelectedLongNativeCaps S pressure.val)
    (hSiteBudget : ∀ (M σ : ℝ), 0 ≤ M → 0 ≤ σ → σ ≤ pressure.val / 4 →
      ∃ Bsite > (0 : ℝ), ∀ᶠ β : ℝ in Filter.atTop,
        ∀ _hβ : β ∈ (F.D.slice β).betaRange, ∃ Nsite : ℕ,
          ∀ Nseed, max N Nsite ≤ Nseed →
            UVSectionLongNativeSeedFloor Nsite Nseed ∧
            ∀ x : S8ReceiverTuple S Nseed β,
              UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
                (pressure.val / 16) M σ Bsite ∧
              UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
                (pressure.val / 16) S.H.property hlo (by positivity [pressure.property])) :
    ∃ C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo, ∃ extBound : ℝ,
      S8SelectedLongNativeCapsDiagonalAt S pressure.val extBound ∧
        C.extBound = extBound := by
  classical
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  obtain ⟨Msite, hMsite, hFastSampleAll⟩ :=
    uvSectionLongNativeFastSampleMassCap_uniform_of_chartCaps S
  obtain ⟨Bsite, hBsite, hSiteEvent⟩ := hSiteBudget Msite (pressure.val / 4)
    hMsite.le (by positivity [pressure.property]) (by linarith)
  obtain ⟨MInv, κline, Ci, Cg, c₁, extBound, hExtBound, hExtMass, hReserve,
      hMInv, hκline, hCi, hCg, hc₁, hCiLine, hReceiverCap, hFastRate,
      hκlineFloor, hSelectedDatum⟩ := hSelected.diagonal
  let εbase : ConditionalRGDegreeParameter := ⟨1 / 2, by norm_num, by norm_num⟩
  let base := vacuumPlanar_memberScaleCaps_of_supportBound εbase S.support.val
    S.support.property 1 one_pos
  let sCap := Classical.choose base
  let baseTail := Classical.choose_spec base
  let κShellBase := s8LongNativePlanarShellRate S.support
  have hRateBase : κShellBase = Classical.choose baseTail := by rfl
  let hTailκ := Classical.choose_spec baseTail
  let ρShellBase := Classical.choose hTailκ
  let hTailρ := Classical.choose_spec hTailκ
  let δShellBase := Classical.choose hTailρ
  let hTailδ := Classical.choose_spec hTailρ
  let CiShellBase := Classical.choose hTailδ
  let hTailCi := Classical.choose_spec hTailδ
  let CgShellBase := Classical.choose hTailCi
  let hTailCg := Classical.choose_spec hTailCi
  let CpShellBase := Classical.choose hTailCg
  let hTailCp := Classical.choose_spec hTailCg
  let Ci'ShellBase := Classical.choose hTailCp
  let hTailCi' := Classical.choose_spec hTailCp
  let Cg'ShellBase := Classical.choose hTailCi'
  let hTailCg' := Classical.choose_spec hTailCi'
  let Cp'ShellBase := Classical.choose hTailCg'
  rcases Classical.choose_spec hTailCg' with
    ⟨hsCap, hsCapOne, hκShellBase, hρShellBase, hδShellBase, hCiShellBase,
      hCgShellBase, hCpShellBase, hCi'ShellBase, hCg'ShellBase, hCp'ShellBase,
      hCapsFor, hShellFor⟩
  let inverse := vacuumPlanar_memberInverseReserves_of_supportBound
    S.support.val S.floorRate.val S.support.property S.floorRate.property
  have hScaleCap : S.s.val ≤ min (Classical.choose base / 4)
      (Classical.choose inverse) := by
    simpa only [uvSectionS8JointMemberScaleInverseCap, base, inverse] using S.scaleCap
  have hSBase : S.s.val ≤ sCap := by
    have hQuarter : S.s.val ≤ sCap / 4 := by
      simpa only [sCap] using hScaleCap.trans (min_le_left ..)
    nlinarith [hQuarter, hsCap]
  have hRate : a ≤ S.floorRate.val := by
    have hFactor : 1 ≤ Real.rpow 2 (1 / 4 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have ha : 0 ≤ a := by dsimp [a]; positivity [S.H.property, S.κ.property]
    calc
      a = 1 * a := by ring
      _ ≤ Real.rpow 2 (1 / 4 : ℝ) * a := mul_le_mul_of_nonneg_right hFactor ha
      _ ≤ κline := hFastRate
      _ ≤ S.floorRate.val := hκlineFloor
  let Mline := max MInv S.P.C.rowMass
  let legBound := 2 * Fintype.card JetLeg * S.P.C.externalMass *
    (Real.exp a * (10 + 12 * CiShellBase))
  have hMline : 0 ≤ Mline := by dsimp [Mline]; positivity [hMInv, S.P.C.rowMass_pos.le]
  have hLegBound : 0 ≤ legBound := by
    dsimp [legBound]
    positivity [S.P.C.externalMass_pos, hCiShellBase]
  have hExternalRate : ∀ (β : ℝ) (Nseed : ℕ)
      (x : S8ReceiverTuple S Nseed β),
      UVSectionLongNativeExternalRate (s8DatumOfTuple S x) := by
    intro β Nseed x
    exact hSelected.externalRate x.p.i
  have hFastLineNorm : ∀ (β : ℝ) (Nseed : ℕ)
      (x : S8ReceiverTuple S Nseed β),
      UVSectionLongNativeFastLineNormCap (s8DatumOfTuple S x) κline Mline := by
    intro β Nseed x
    let d := s8DatumOfTuple S x
    let eLine := (κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (S.s.val / 2)
    have hden₂ : 1 ≤ Real.sqrt (Real.sqrt 2) := by
      have hroot₂ : 1 ≤ Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg (2 : ℝ)]
      nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (2 : ℝ)), Real.sqrt_nonneg (Real.sqrt 2)]
    have hscaleRoot : Real.sqrt (S.s.val / 2) ≤ Real.sqrt S.s.val :=
      Real.sqrt_le_sqrt (by nlinarith [S.s.property.le])
    have hrateLine : eLine ≤ S.P.C.rowExponent := by
      have hdiv : κline / Real.sqrt (Real.sqrt 2) ≤ κline := div_le_self hκline.le hden₂
      calc
        eLine ≤ κline * Real.sqrt (S.s.val / 2) :=
          mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
        _ ≤ κline * Real.sqrt S.s.val :=
          mul_le_mul_of_nonneg_left hscaleRoot hκline.le
        _ ≤ S.floorRate.val * Real.sqrt S.s.val :=
          mul_le_mul_of_nonneg_right hκlineFloor (Real.sqrt_nonneg _)
        _ ≤ S.P.C.rowExponent := (hSelected.externalRate x.p.i).2
    have hsetup := uvSectionLongNativeFrameSetup_eq_packetSource d
    have hFrameKernel (z : ℤ × ℤ) :
        dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z =
          dressedSourceFastSpatialMatrixElement (S.P.fast d.i) d.y z := by
      unfold dressedSourceFastSpatialMatrixElement dressedSourceFastCoefficientIntegrand
      rw [hsetup]
    have hKernel (z : ℤ × ℤ) :
        (S.P.K d.i).covariance.kernel d.y z =
          dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z := by
      calc
        _ = dressedSourceFastSpatialMatrixElement (S.P.fast d.i) d.y z := by
          rw [S.P.covariance_eq d.i d.y z]
          rfl
        _ = dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z :=
          (hFrameKernel z).symm
    have hMass := (S.P.K d.i).fastSpatialWeightedMass d.y
    have hMassSummable : Summable (fun z : ℤ × ℤ =>
        firstIntegrationSpatialWeight S.P.C.rowExponent z *
          ‖dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z‖) := by
      simpa only [hKernel] using hMass.1
    rcases hSelectedDatum d.i d.y with ⟨_, _, _, hSelectedSummable, _, _⟩
    have hSelectedSummableFrame : Summable (fun z : ℤ × ℤ =>
        firstIntegrationSpatialWeight eLine z *
          ‖dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z‖) := by
      simpa only [← hFrameKernel] using hSelectedSummable
    have hMassFrameRaw : firstStepPlanarWeightedNorm S.P.C.rowExponent
        (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) ≤ S.P.C.rowMass := by
      simpa only [firstStepPlanarWeightedNorm, hKernel] using hMass.2
    have hMassFrame : firstStepPlanarWeightedNorm S.P.C.rowExponent
        (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) ≤ Mline :=
      hMassFrameRaw.trans (le_max_right _ _)
    have hterm (z : ℤ × ℤ) :
        firstIntegrationSpatialWeight eLine z *
            ‖dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z‖ ≤
          firstIntegrationSpatialWeight S.P.C.rowExponent z *
            ‖dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z‖ := by
      unfold firstIntegrationSpatialWeight
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (show eLine ≤ S.P.C.rowExponent by exact hrateLine)
          (Real.sqrt_nonneg _))
    have hsum : firstStepPlanarWeightedNorm eLine
        (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) ≤
        firstStepPlanarWeightedNorm S.P.C.rowExponent
          (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) := by
      simpa only [firstStepPlanarWeightedNorm] using
        hSelectedSummableFrame.tsum_le_tsum hterm hMassSummable
    simpa only [UVSectionLongNativeFastLineNormCap, d, eLine] using hsum.trans hMassFrame
  have hMemberCaps : ∀ᶠ β : ℝ in Filter.atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nsite : ℕ,
        ∀ Nseed, max N Nsite ≤ Nseed →
          UVSectionLongNativeSeedFloor Nsite Nseed ∧
          ∀ x : S8ReceiverTuple S Nseed β,
            UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
              (pressure.val / 16) Msite (pressure.val / 4) Bsite ∧
            UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
              (pressure.val / 16) S.H.property hlo (by positivity [pressure.property]) ∧
            UVSectionLongNativeFastSampleMassCap (s8DatumOfTuple S x) Msite ∧
            UVSectionLongNativeFastLineData (s8DatumOfTuple S x) κline Ci Cg Mline ∧
            UVSectionLongNativeExternalRate (s8DatumOfTuple S x) ∧
            UVSectionLongNativeWeightedLegRateCap (s8DatumOfTuple S x) a ∧
            UVSectionLongNativeFastLineNormCap (s8DatumOfTuple S x) κline Mline ∧
            (∑' z : QuotientHexVertex (rgPeriodLattice (s8DatumOfTuple S x).T.basis),
              uvWeightedLeg (s8DatumOfTuple S x).G (s8DatumOfTuple S x).frame
                (S.P.O (s8DatumOfTuple S x).i (s8DatumOfTuple S x).y)
                (s8DatumOfTuple S x).nativeIx (S.P.cut (s8DatumOfTuple S x).i)
                ((s8DatumOfTuple S x).receiverRadius
                  (s8DatumOfTuple S x).hReceiverPoint)
                a (S.s.val / 2) 1
                (fun z => uvSectionOwnerDist (s8DatumOfTuple S x).T 0 z.1) z) ≤
      ENNReal.ofReal legBound := by
    filter_upwards [hSiteEvent] with β hSites
    intro hβ
    obtain ⟨Nsite, hNsite⟩ := hSites hβ
    refine ⟨Nsite, ?_⟩
    intro Nseed hseed
    obtain ⟨hFloor, hSiteFor⟩ := hNsite Nseed hseed
    refine ⟨hFloor, ?_⟩
    intro x
    obtain ⟨hSite, hStencil⟩ := hSiteFor x
    let d := s8DatumOfTuple S x
    obtain ⟨ρSelectedShell, δSelectedShell, CiSelectedShell, CgSelectedShell,
        CpSelectedShell, Ci'SelectedShell, Cg'SelectedShell, Cp'SelectedShell,
        _hSelectedScaleCaps, _hSelectedShell, hInverseShell⟩ :=
      uvSectionS8JointMemberPlanarReserves_atSelectedRate d
    have hFastSample := hFastSampleAll β Nseed d
    rcases hSelectedDatum d.i d.y with
      ⟨hColumn, hInverse, hDiagonal, hSummable, hY, hSmall⟩
    have hsetup := uvSectionLongNativeFrameSetup_eq_packetSource d
    have hFrameKernel (z : ℤ × ℤ) :
        dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z =
          dressedSourceFastSpatialMatrixElement (S.P.fast d.i) d.y z := by
      unfold dressedSourceFastSpatialMatrixElement dressedSourceFastCoefficientIntegrand
      rw [hsetup]
    have hInverseFrame : VacuumPlanarMemberInverseReserves
        (sourceFastSetup d.frame.family d.frame.member) (S.P.O d.i d.y) MInv := by
      rw [hsetup]
      exact hInverse
    have hMInvLine : MInv ≤ Mline := by dsimp [Mline]; exact le_max_left _ _
    have hInverseFrameMass : VacuumPlanarMemberInverseReserves
        (sourceFastSetup d.frame.family d.frame.member) (S.P.O d.i d.y) Mline := by
      intro j w
      rcases hInverseFrame j w with ⟨hnonzero, hband, hsum, hhalf, hc, hG, hV⟩
      refine ⟨hnonzero, hband, hsum, hhalf, ?_, ?_, ?_⟩
      · intro x
        exact (hc x).trans hMInvLine
      · intro x
        exact (hG x).trans hMInvLine
      · intro V
        rcases hV V with ⟨hdet, hrow⟩
        exact ⟨hdet, fun x y => (hrow x y).trans (by nlinarith [hMInvLine])⟩
    have hSummableFrame : Summable (fun z : ℤ × ℤ =>
        firstIntegrationSpatialWeight ((κline / Real.sqrt (Real.sqrt 2)) *
          Real.sqrt (S.s.val / 2)) z *
          ‖dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member z‖) := by
      simpa only [← hFrameKernel] using hSummable
    have hYFrame : ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤ S.s.val := by
      rw [hsetup]
      exact hY
    have hFastData : UVSectionLongNativeFastLineData d κline Ci Cg Mline :=
      ⟨hInverseFrameMass, hDiagonal, hSummableFrame, hYFrame, hSmall⟩
    have hWeightedHere : UVSectionLongNativeWeightedLegRateCap d a := by
      simpa only [UVSectionLongNativeWeightedLegRateCap] using hSelected.planarRate
    have hWeightedBase : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κShellBase := by
      calc
        _ ≤ s8LongNativePlanarShellRate S.support := hSelected.planarRate
        _ = κShellBase := by rfl
    have hFastScale : (S.P.fast d.i).s₀.val = S.s.val := rfl
    have hCapsBase := hCapsFor S.s.val S.b S.s.property hSBase S.star
    have hScaleCaps : VacuumPlanarMemberScaleCaps d.ε S.s.val S.b
        ρShellBase δShellBase CiShellBase CgShellBase Ci'ShellBase Cg'ShellBase Cp'ShellBase :=
      vacuumPlanarMemberScaleCaps_of_halfParameter d.ε d.hεHalf hCapsBase
    have hFastSupport : firstStepFamilyMovingSupportConstant (S.P.fast d.i).source =
        S.support.val := S.P.support_eq d.i
    have hShellBaseRaw := hShellFor d.i.val (S.P.fast d.i) rfl hFastSupport.le
      (show (S.P.fast d.i).s₀.val ≤ Classical.choose base by
        simpa only [hFastScale, sCap] using hSBase)
      d.y (S.P.O d.i d.y) (S.P.chart d.i d.y)
    have hShellBase : VacuumPlanarSelectedShellBudgets (S.P.O d.i d.y)
        κShellBase CiShellBase CgShellBase CpShellBase Ci'ShellBase Cg'ShellBase Cp'ShellBase := by
      simpa only [hRateBase] using hShellBaseRaw
    have hScaleCapsShell : VacuumPlanarMemberScaleCaps d.ε
        (infraredScale (S.P.O d.i d.y).shell 0) S.b
        ρShellBase δShellBase CiShellBase CgShellBase Ci'ShellBase Cg'ShellBase Cp'ShellBase := by
      have hStar : (S.P.O d.i d.y).shell.dStar.val = S.s.val :=
        (congrArg Subtype.val (S.P.chart d.i d.y).1).trans hFastScale
      have hscale : infraredScale (S.P.O d.i d.y).shell 0 = S.s.val := by
        change (S.P.O d.i d.y).shell.dStar.val / (2 : ℝ) ^ 0 = S.s.val
        rw [hStar]
        norm_num
      rw [hscale]
      exact hScaleCaps
    have hFastWeighted := hWeightedHere
    have hFastWeightedBase := hWeightedBase
    obtain ⟨hCorrectionControl⟩ := hShellBase.1
    have hExternal := hSelected.externalRate d.i
    have hScaleShell : infraredScale (S.P.O d.i d.y).shell 0 = S.s.val := by
      have hStar : (S.P.O d.i d.y).shell.dStar.val = S.s.val :=
        (congrArg Subtype.val (S.P.chart d.i d.y).1).trans hFastScale
      change (S.P.O d.i d.y).shell.dStar.val / (2 : ℝ) ^ 0 = S.s.val
      rw [hStar]
      norm_num
    have hExternalFloor : S.floorRate.val *
        Real.sqrt (infraredScale (S.P.O d.i d.y).shell 0) ≤ S.P.C.externalExponent := by
      rw [hScaleShell]
      exact hExternal.1
    have hScaleEq : (sourceFastSetup d.frame.family d.frame.member).s0.val =
        infraredScale (S.P.O d.i d.y).shell 0 := by
      rw [uvSectionLongNativeFrameSetup_eq_packetSource d, hScaleShell]
      rfl
    have hInverseShellFrame : VacuumPlanarMemberInverseReserves
        (sourceFastSetup d.frame.family d.frame.member) (S.P.O d.i d.y)
        (CpSelectedShell + Cp'SelectedShell + S.floorRate.val / 320) := by
      rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
      exact hInverseShell
    have hYfast : ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤
        infraredScale (S.P.O d.i d.y).shell 0 := by
      rw [uvSectionLongNativeFrameSetup_eq_packetSource d, hScaleShell]
      calc
        ‖d.y.val‖ ≤ physicalChartParameterNorm d.y.val :=
          vacuumPlanar_memberParameter_norm_le d.y.val
        _ ≤ S.b * S.s.val := d.y.property
        _ ≤ S.s.val := mul_le_of_le_one_left S.s.property.le S.star
    have hLeg := uvWeightedLeg_tsum_le_of_packetMember_caps_and_floorRate
      (Cg := CgShellBase)
      S.P d.i d.G d.frame (S.P.O d.i d.y) d.nativeIx
      (d.receiverRadius d.hReceiverPoint) hCorrectionControl hScaleCapsShell
      hCi'ShellBase.le
      hScaleEq hYfast hInverseShellFrame d.hReceiverNonzero
      (by dsimp [a]; positivity [S.H.property, S.κ.property])
      ⟨S.floorRate.val, S.floorRate.property⟩ hExternalFloor hRate hFastWeightedBase
      (by rw [hScaleShell]; positivity [S.s.property])
      (by rw [hScaleShell]; exact hReceiver.scale_le_one)
      hCorrectionControl.line_pos.le d.y
    have hLeg' :
        (∑' z : QuotientHexVertex (rgPeriodLattice d.T.basis),
          uvWeightedLeg d.G d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
            (d.receiverRadius d.hReceiverPoint) a (S.s.val / 2) 1
            (fun z => uvSectionOwnerDist d.T 0 z.1) z) ≤ ENNReal.ofReal legBound := by
      simpa only [legBound, a, hScaleShell] using hLeg
    have hExternal' : UVSectionLongNativeExternalRate d := hExternal
    exact ⟨hSite, hStencil, hFastSample, hFastData, hExternal', hWeightedHere,
      hFastLineNorm β Nseed x, hLeg'⟩
  refine ⟨{
    Msite := Msite
    Bsite := Bsite
    κline := κline
    Ci := Ci
    Cg := Cg
    Mline := Mline
    c₁ := c₁
    extBound := extBound
    legBound := legBound
    hMsite := hMsite.le
    hBsite := hBsite
    hκline := hκline
    hCi := hCi
    hCg := hCg
    hMline := hMline
    hc₁ := hc₁
    hExt := hExtBound
    hLegBound := hLegBound
    hReceiverCap := hReceiverCap
    hReceiverLine := hCiLine
    hRate := hRate
    hFastRate := hFastRate
    hReserve := hReserve
    hColumn := fun i z T twist => (hSelectedDatum i z).1 T twist
    memberCaps := hMemberCaps }, extBound, ?_, rfl⟩
  exact ⟨MInv, κline, Ci, Cg, c₁, hExtBound, hExtMass, hReserve, hMInv,
    hκline, hCi, hCg, hc₁, hCiLine, hReceiverCap, hFastRate, hκlineFloor,
    hSelectedDatum⟩

/-- The selected-member family-mass input, with the original nonempty interface. -/
theorem uvSectionLongNativeFamilyMassInputs_of_selectedContracts
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x}) (N : ℕ)
    (lo : ℝ) (hlo : 0 < lo)
    (hReceiver : S8SelectedReceiverGuards S pressure)
    (hSelected : S8SelectedLongNativeCaps S pressure.val)
    (hSiteBudget : ∀ (M σ : ℝ), 0 ≤ M → 0 ≤ σ → σ ≤ pressure.val / 4 →
      ∃ Bsite > (0 : ℝ), ∀ᶠ β : ℝ in Filter.atTop,
        ∀ _hβ : β ∈ (F.D.slice β).betaRange, ∃ Nsite : ℕ,
          ∀ Nseed, max N Nsite ≤ Nseed →
            UVSectionLongNativeSeedFloor Nsite Nseed ∧
            ∀ x : S8ReceiverTuple S Nseed β,
              UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
                (pressure.val / 16) M σ Bsite ∧
              UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
                (pressure.val / 16) S.H.property hlo (by positivity [pressure.property])) :
    Nonempty (UVSectionLongNativeFamilyMassInputs S pressure N lo hlo) := by
  obtain ⟨C, _, _, _⟩ := uvSectionLongNativeFamilyMassInputs_of_selectedContracts_withExtBound
    S pressure N lo hlo hReceiver hSelected hSiteBudget
  exact ⟨C⟩

end TiltedIsing.Impl.RG.Packet3
