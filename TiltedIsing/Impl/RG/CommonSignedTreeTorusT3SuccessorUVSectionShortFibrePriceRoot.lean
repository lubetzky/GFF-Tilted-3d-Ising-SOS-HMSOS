-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceComparison
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionLineMarks
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalLatticeDecay

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor
open scoped Matrix Topology ENNReal InnerProductSpace

attribute [local instance] Classical.propDecidable

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

variable {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
  {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
  {P : VacuumPacketOneMember W support s b} {β : ℝ}

/-- Express the short root defect in the principal section normalization.
The nonzero-image bounds for both colours have unit Fourier prefactors
after the reciprocal native gauge. -/
theorem uvSectionS8ShortRootDefect_le_of_weightedProfiles
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0)
    {M κ sc Ci Cg κ' sc' Ci' Cg' a A B E J : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ sc Ci Cg)
    (HN : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' sc' Ci' Cg')
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (j : FiniteVolumeJetIndex Γ[d.T]) (p : Fin (Fintype.card X[d.T]) × Fin 2)
    {u : ℂ} (hu : u ≠ 0) (L : ℂ)
    (hL : Tendsto (fun t => uvSectionS8ShortImageReceiver d t j p 0) 𝓕 (𝓝 L)) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let K := (P.K d.i).externalKernel d.y
    let scale : ℂ := Real.sqrt P.C.scale
    let gauge := torusFirstStepModeGauge d.G.twist
    let v := scale / u
    let w := jetKernelOneStepLineWeight a (s.val / 2)
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
    let res f := uvKernelRes (fun x => -uvSectionReducedKernel S O f x)
    let ext f := uvKernelTwist (finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f))⁻¹ K
    let black f := uvKernelConv (ext f) (res f)
    let white f := uvKernelConv (ext f)
      (uvKernelConv (res f) (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))
    u * (gauge * scale⁻¹) = -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹) →
    u⁻¹ * scale = -(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ * gauge)) →
    momentumNorm (rgIntegerDisplacement owner) ≤ vacuumTreeSystole d.T / 4 →
    Summable (fun x => w x * ‖K x‖) → (∑' x, w x * ‖K x‖) ≤ E →
    (∀ f, Summable (fun x => w x * ‖black f x‖) ∧ (∑' x, w x * ‖black f x‖) ≤ A) →
    (∀ f, Summable (fun x => w x * ‖white f x‖) ∧ (∑' x, w x * ‖white f x‖) ≤ B) →
    (∀ f m, ‖lastMode_compensatingJetCoefficient S f m‖ ≤ J) →
    ‖(if p.2 = 0 then v else v⁻¹) *
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p (j.2.1 0, 0) -
      (if p.2 = 0 then scale else scale⁻¹) * L‖ ≤
      (A + E + J * B) *
        Real.exp (-a * Real.sqrt ((s.val / 2) * (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2)))) := by
  classical
  intro O S K scale gauge v w owner res ext black white huW huB hOwner hK hEM hBlack hWhite hComp
  let decay := Real.exp (-a * Real.sqrt ((s.val / 2) * (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2))))
  have hScale : scale ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 P.C.scale_pos).ne'
  have hGauge : ‖gauge‖ = 1 := by
    simp [gauge, torusFirstStepModeGauge, Complex.norm_exp, Complex.mul_re]
  have hvW : v * u = scale := div_mul_cancel₀ _ hu
  have hvB : v⁻¹ * u⁻¹ = scale⁻¹ := by
    rw [← mul_inv, hvW]
  have hwhiteFactor : ‖v‖ * ‖u * (gauge * scale⁻¹)‖ = 1 := by
    rw [← norm_mul, show v * (u * (gauge * scale⁻¹)) = gauge by
      rw [← mul_assoc, hvW, mul_left_comm, mul_inv_cancel₀ hScale, mul_one], hGauge]
  have hblackFactor : ‖v⁻¹‖ * ‖u⁻¹ * scale‖ = 1 := by
    rw [← norm_mul, ← mul_assoc, hvB, inv_mul_cancel₀ hScale, norm_one]
  have hMN : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) O M := by
    rw [uvSection_shortReceiver_setup_eq d]
    exact hM
  rcases p with ⟨i, c⟩
  fin_cases c
  · change ‖v * uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i)
      d.receivingRadius (i, 0) (j.2.1 0, 0) - scale * L‖ ≤ (A + E + J * B) * decay
    by_cases hSupported : ∃ (f : Fin 2) (m : Option (Fin 2)),
        j.2.1 0 = (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit)
    · obtain ⟨f, m, hf⟩ := hSupported
      have hNeg : momentumNorm (rgIntegerDisplacement (-owner)) ≤ vacuumTreeSystole d.T / 4 := by
        have he : rgIntegerDisplacement (-owner) = -rgIntegerDisplacement owner := by
          ext <;> simp [rgIntegerDisplacement]
        rwa [he, uvMomentumNorm_neg]
      have hDef := uvSectionS8ShortWhiteReceiver_rootDefect_le d hr hM H HN ha j i f m hf u L
        huW hL hNeg hK hEM (hWhite f).1 (hWhite f).2
      change ‖uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i)
        d.receivingRadius (i, 0) (j.2.1 0, 0) - u * L‖ ≤
        ‖u * (gauge * scale⁻¹)‖ *
          ((E + ‖lastMode_compensatingJetCoefficient S f m‖ * B) * decay) at hDef
      rw [← hvW, mul_assoc v u, ← mul_sub, norm_mul]
      refine (mul_le_mul_of_nonneg_left hDef (norm_nonneg _)).trans ?_
      rw [← mul_assoc, hwhiteFactor, one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right (hComp f m) hB])
        (Real.exp_nonneg _)
    · have hOff : ∀ f : Fin 2, ∀ m : Option (Fin 2),
          j.2.1 0 ≠ (jetWhiteLabel f, m.elim JetMultiIndex.zero JetMultiIndex.unit) := by
        push Not at hSupported
        exact hSupported
      have hNative := uvSection_shortNativeReceiver_eq_zero_of_unsupported d.G d.frame O
        hMN HN d.nativeIx (P.cut d.i) hr i 0 (j.2.1 0) 0 (by simpa using hOff)
      have hZero := uvSectionS8ShortImageReceiver_tendsto_zero_of_unsupported d hM (i, 0) j 0
        (by simpa using hOff)
      rw [tendsto_nhds_unique hL hZero, hNative]
      simpa only [mul_zero, sub_zero, norm_zero] using
        mul_nonneg (add_nonneg (add_nonneg hA hE) (mul_nonneg hJ hB)) (show 0 ≤ decay from Real.exp_nonneg _)
  · change ‖v⁻¹ * uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i)
      d.receivingRadius (i, 1) (j.2.1 0, 0) - scale⁻¹ * L‖ ≤ (A + E + J * B) * decay
    by_cases hSupported : ∃ f : Fin 2, j.2.1 0 = (jetBlackLabel f, JetMultiIndex.zero)
    · obtain ⟨f, hf⟩ := hSupported
      have hDef := uvSectionS8ShortBlackReceiver_rootDefect_le d hr hM HN ha j i f hf
        u⁻¹ L huB hL hOwner (hBlack f).1 (hBlack f).2
      change ‖uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i)
        d.receivingRadius (i, 1) (j.2.1 0, 0) - u⁻¹ * L‖ ≤ ‖u⁻¹ * scale‖ * (A * decay) at hDef
      rw [← hvB, mul_assoc v⁻¹ u⁻¹, ← mul_sub, norm_mul]
      refine (mul_le_mul_of_nonneg_left hDef (norm_nonneg _)).trans ?_
      rw [← mul_assoc, hblackFactor, one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hJ hB]) (Real.exp_nonneg _)
    · have hOff : ∀ f : Fin 2, j.2.1 0 ≠ (jetBlackLabel f, JetMultiIndex.zero) := by
        push Not at hSupported
        exact hSupported
      have hNative := uvSection_shortNativeReceiver_eq_zero_of_unsupported d.G d.frame O
        hMN HN d.nativeIx (P.cut d.i) hr i 1 (j.2.1 0) 0 (by simpa using hOff)
      have hZero := uvSectionS8ShortImageReceiver_tendsto_zero_of_unsupported d hM (i, 1) j 0
        (by simpa using hOff)
      rw [tendsto_nhds_unique hL hZero, hNative]
      simpa only [mul_zero, sub_zero, norm_zero] using
        mul_nonneg (add_nonneg (add_nonneg hA hE) (mul_nonneg hJ hB)) (show 0 ≤ decay from Real.exp_nonneg _)

/-- The selected exterior profile and the two weighted resolvent estimates
give the full black and compensated white convolution masses. -/
theorem uvSectionS8ShortReceiverProfiles_weighted_of_memberCaps
    (d : UVSectionS8PhysicalDatum F P β) {κ sc Cint Cgram a : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b' ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε sc b' ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (ha : 0 ≤ a)
    (hscale : (sourceFastSetup (P.fast d.i) d.y).s0.val = sc)
    (hy : ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ sc)
    (hrate : a * Real.sqrt (s.val / 2) ≤ κ * Real.sqrt (sc / 2))
    (hExt : a * Real.sqrt (s.val / 2) ≤ P.C.externalExponent) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let K := (P.K d.i).externalKernel d.y
    let w := jetKernelOneStepLineWeight a (s.val / 2)
    let res f := uvKernelRes (fun x => -uvSectionReducedKernel S O f x)
    let ext f := uvKernelTwist (finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f))⁻¹ K
    let black f := uvKernelConv (ext f) (res f)
    let white f := uvKernelConv (ext f)
      (uvKernelConv (res f) (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))
    (Summable (fun x => w x * ‖K x‖) ∧ (∑' x, w x * ‖K x‖) ≤ P.C.externalMass) ∧
    (∀ f, Summable (fun x => w x * ‖black f x‖) ∧
      (∑' x, w x * ‖black f x‖) ≤ P.C.externalMass * 2) ∧
    (∀ f, Summable (fun x => w x * ‖white f x‖) ∧
      (∑' x, w x * ‖white f x‖) ≤ P.C.externalMass * (2 * (Cint / sc))) := by
  intro O S K w res ext black white
  have hhalf := (half_pos s.property).le
  have hW (x : Pt) : w x ≤ firstIntegrationSpatialWeight P.C.externalExponent x := by
    have hNorm : ‖rgIntegerDisplacement x‖ ≤ momentumNorm (rgIntegerDisplacement x) := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, momentumNorm]
      constructor
      · rw [← Real.sqrt_sq_eq_abs (rgIntegerDisplacement x).1]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      · rw [← Real.sqrt_sq_eq_abs (rgIntegerDisplacement x).2]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    unfold w jetKernelOneStepLineWeight firstIntegrationSpatialWeight
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul hhalf, ← mul_assoc]
    exact mul_le_mul hExt (Real.sqrt_le_sqrt hNorm) (Real.sqrt_nonneg _) P.C.externalExponent_pos.le
  have hpt (x : Pt) : w x * ‖K x‖ ≤ firstIntegrationSpatialWeight P.C.externalExponent x * ‖K x‖ :=
    mul_le_mul_of_nonneg_right (hW x) (norm_nonneg _)
  have hBig := (P.K d.i).external_summable d.y
  have hSum : Summable (fun x => w x * ‖K x‖) :=
    hBig.of_nonneg_of_le (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hpt
  have hMass : (∑' x, w x * ‖K x‖) ≤ P.C.externalMass :=
    (hSum.tsum_le_tsum hpt hBig).trans ((P.K d.i).external_mass d.y)
  have hTwist (f : Fin 2) (x : Pt) : w x * ‖ext f x‖ = w x * ‖K x‖ := by
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f)
    change w x * ‖uvKernelTwist phase⁻¹ K x‖ = _
    simp only [uvKernelTwist, norm_mul, show ‖(phase⁻¹) x‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
  have hWeight : ∀ x : Pt, 1 ≤ w x := one_le_jetKernelOneStepLineWeight ha
  have hSub : ∀ x y : Pt, w (x + y) ≤ w x * w y :=
    jetKernelOneStepLineWeight_add_le ha hhalf
  have hFrameScale : (sourceFastSetup d.frame.family d.frame.member).s0.val = sc := by
    rw [uvSection_shortReceiver_setup_eq d]
    exact hscale
  have hFrameY : ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤ sc := by
    rw [uvSection_shortReceiver_setup_eq d]
    exact hy
  refine ⟨⟨hSum, hMass⟩, ?_, ?_⟩
  · intro f
    have hTw : Summable (fun x => w x * ‖ext f x‖) := by simpa only [hTwist] using hSum
    have hRes := uvSectionResolvent_weighted_l1_of_memberScaleCaps_atRate
      S O H hCaps hCi' hscale hy ha hhalf hrate f
    obtain ⟨hsum, hmass⟩ := uvKernelConv_weighted_l1 hWeight hSub hTw hRes.1
    refine ⟨hsum, hmass.trans (mul_le_mul ?_ hRes.2 ?_ ?_)⟩
    · simpa only [hTwist] using hMass
    · exact tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    · exact P.C.externalMass_pos.le
  · intro f
    have hTw : Summable (fun x => w x * ‖ext f x‖) := by simpa only [hTwist] using hSum
    have hRes := uvSection_memberWhiteResolventConvolution_weighted_l1_atRate
      d.G d.frame O H hCaps hCi' hFrameScale hFrameY hhalf hrate f
    rw [uvSection_shortReceiver_setup_eq d] at hRes
    obtain ⟨hsum, hmass⟩ := uvKernelConv_weighted_l1 hWeight hSub hTw hRes.1
    refine ⟨hsum, hmass.trans (mul_le_mul ?_ hRes.2 ?_ ?_)⟩
    · simpa only [hTwist] using hMass
    · exact tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    · exact P.C.externalMass_pos.le

/-- The free receiver reserve and the two pinned prices bound the normalized
chart sum with one common connected activity and one common pinned leg. -/
theorem uvSectionS8Short_scaledMass_enorm_le_of_receiverPrices
    {n : ℕ} {value chartScale intact covariance defect pinned free receiverCap θ : ℝ}
    {defectCap covarianceCap pinCap decay : ℝ} {activity leg : ℝ≥0∞}
    (hScale : 0 ≤ chartScale) (hFree : 0 ≤ free) (hIntact : 0 ≤ intact) (hCov : 0 ≤ covariance)
    (hDefect : 0 ≤ defect) (hPinned : 0 ≤ pinned)
    (hDefectCap : 0 ≤ defectCap) (hCovCap : 0 ≤ covarianceCap) (hPinCap : 0 ≤ pinCap)
    (hDecay : 0 ≤ decay) (hCap : 1 ≤ receiverCap) (hθ : chartScale * receiverCap ≤ θ)
    (hChart : value ≤ chartScale ^ (n + 2) * ((intact * defect + covariance * pinned) * free))
    (hFreePrice : free ≤ receiverCap ^ (n + 1))
    (hIntactPrice : ENNReal.ofReal intact ≤ activity)
    (hCovPrice : ENNReal.ofReal covariance ≤ ENNReal.ofReal (covarianceCap * decay) * activity)
    (hDefectPrice : ENNReal.ofReal defect ≤ ENNReal.ofReal (defectCap * decay) * leg)
    (hPinnedPrice : ENNReal.ofReal pinned ≤ ENNReal.ofReal pinCap * leg) :
    ENNReal.ofReal value ≤
      ENNReal.ofReal (θ ^ (n + 2) * (defectCap + covarianceCap * pinCap) * decay) *
        (activity * leg) := by
  have hReceiver : 0 ≤ receiverCap := zero_le_one.trans hCap
  have hPower : chartScale ^ (n + 2) * free ≤ θ ^ (n + 2) := by
    calc
      _ ≤ chartScale ^ (n + 2) * receiverCap ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hFreePrice (pow_nonneg hScale _)
      _ ≤ chartScale ^ (n + 2) * receiverCap ^ (n + 2) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hScale _)
        rw [pow_succ receiverCap (n + 1)]
        exact le_mul_of_one_le_right (pow_nonneg hReceiver _) hCap
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hScale hReceiver) hθ _
  have hCombined : ENNReal.ofReal (intact * defect + covariance * pinned) ≤
      ENNReal.ofReal ((defectCap + covarianceCap * pinCap) * decay) * (activity * leg) := by
    rw [ENNReal.ofReal_add (mul_nonneg hIntact hDefect) (mul_nonneg hCov hPinned),
      ENNReal.ofReal_mul hIntact, ENNReal.ofReal_mul hCov]
    refine (add_le_add (mul_le_mul' hIntactPrice hDefectPrice)
      (mul_le_mul' hCovPrice hPinnedPrice)).trans_eq ?_
    have hRearrange : (covarianceCap * decay) * pinCap = covarianceCap * pinCap * decay := by ring
    rw [show activity * (ENNReal.ofReal (defectCap * decay) * leg) =
      ENNReal.ofReal (defectCap * decay) * (activity * leg) by ac_rfl,
      show (ENNReal.ofReal (covarianceCap * decay) * activity) * (ENNReal.ofReal pinCap * leg) =
        (ENNReal.ofReal (covarianceCap * decay) * ENNReal.ofReal pinCap) * (activity * leg) by ac_rfl,
      ← ENNReal.ofReal_mul (mul_nonneg hCovCap hDecay), hRearrange,
      ← add_mul, ← ENNReal.ofReal_add (mul_nonneg hDefectCap hDecay)
        (mul_nonneg (mul_nonneg hCovCap hPinCap) hDecay), ← add_mul]
  refine (ENNReal.ofReal_le_ofReal hChart).trans ?_
  rw [show chartScale ^ (n + 2) * ((intact * defect + covariance * pinned) * free) =
    (chartScale ^ (n + 2) * free) * (intact * defect + covariance * pinned) by ring,
    ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hScale _) hFree)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hPower) hCombined).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ((mul_nonneg hScale hReceiver).trans hθ) _)]
  rw [mul_assoc (θ ^ (n + 2))]

/-- The defect and principal root sum pay the same spatial weight at the
emitting owner. Only the defect spends its share of the image decay. -/
theorem uvSectionS8ShortRootSums_le_of_tail_and_plane_mass
    (d : UVSectionS8PhysicalDatum F P β) (p : Fin (Fintype.card X[d.T]) × Fin 2)
    {a c B A : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (hsc : s.val / 2 ≤ 1)
    (native principal : JetLeg → ℂ) :
    let sc := s.val / 2
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
    let weight (α : JetLeg) := sc ^ α.2.order
    let rootLength := uvFieldPrincipalOutgoingLength (uvSectionOwners d.T 0) p 0
    let tail := Real.sqrt (sc * (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2)))
    let leg := Real.exp (-c * Real.sqrt (sc * momentumNorm (rgIntegerDisplacement owner)))
    momentumNorm (rgIntegerDisplacement owner) ≤ vacuumTreeSystole d.T / 4 →
    (∀ α, ‖native α - principal α‖ ≤ B * Real.exp (-(a + c) * tail)) →
    (∑ α, ‖principal α‖ * weight α * Real.exp (c * Real.sqrt (sc * rootLength))) ≤ A →
    (∑ α, weight α * ‖native α - principal α‖) ≤
      (Fintype.card JetLeg : ℝ) * B * Real.exp (-a * tail) * leg ∧
    (∑ α, weight α * ‖principal α‖) ≤ A * leg := by
  intro sc owner weight rootLength tail leg hOwner hDef hPlane
  have hs : 0 ≤ sc := (half_pos s.property).le
  have hWeight (α : JetLeg) : 0 ≤ weight α := pow_nonneg hs _
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ ∑ _ : JetLeg, B * Real.exp (-a * tail) * leg := by
        apply Finset.sum_le_sum
        intro α _
        have hSqrt : Real.sqrt (sc * momentumNorm (rgIntegerDisplacement owner)) ≤ tail := by
          have hsys := (uvVacuumTreeSystole_pos d.T).le
          have hden : Real.sqrt 2 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
          have hRatio : vacuumTreeSystole d.T / 4 ≤ 3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2) := by
            apply (le_div_iff₀ (by positivity)).mpr
            convert mul_le_mul_of_nonneg_left hden hsys using 1 <;> ring
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hOwner.trans hRatio) hs)
        have h₂ : ‖native α - principal α‖ ≤ B * Real.exp (-a * tail) * leg := by
          refine (hDef α).trans ?_
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            linarith [mul_le_mul_of_nonneg_left hSqrt hc])) hB
        exact (mul_le_mul_of_nonneg_right (show weight α ≤ 1 from pow_le_one₀ hs hsc)
          (norm_nonneg _)).trans (by simpa only [one_mul] using h₂)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · let q := c * Real.sqrt (sc * momentumNorm (rgIntegerDisplacement owner))
    have hLen : momentumNorm (rgIntegerDisplacement owner) = rootLength := by
      change momentumNorm (rgIntegerDisplacement owner) =
        firstIntegrationLatticeLength (if p.2 = 0 then 0 - owner else owner - 0)
      split_ifs
      · rw [zero_sub]
        change momentumNorm (rgIntegerDisplacement owner) = momentumNorm (rgIntegerDisplacement (-owner))
        rw [show rgIntegerDisplacement (-owner) = -rgIntegerDisplacement owner by
          ext <;> simp [rgIntegerDisplacement], uvMomentumNorm_neg]
      · rw [sub_zero]; rfl
    have hExp : Real.exp q ≤ Real.exp (c * Real.sqrt (sc * rootLength)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLen.le hs)) hc)
    have hsum : (∑ α, weight α * ‖principal α‖) * Real.exp q ≤ A := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun α _ => ?_).trans hPlane
      rw [mul_comm (weight α)]
      exact mul_le_mul_of_nonneg_left hExp (mul_nonneg (norm_nonneg _) (hWeight α))
    refine ((le_div_iff₀ (Real.exp_pos q)).mpr hsum).trans_eq ?_
    have hLeg : leg = Real.exp (-q) := by
      dsimp only [leg, q]
      rw [neg_mul]
    rw [hLeg, Real.exp_neg, div_eq_mul_inv]

/-- The pinned spatial price at the root-centred lift of a coloured emitter. -/
@[expose] noncomputable def uvSectionS8ShortSpatialLeg (T : RGTorusShape) (c sc : ℝ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c * Real.sqrt (sc * uvSectionOwnerDist T 0 x.1)))

/-- The pinned spatial prices have summable mass bounded by a common plane
sum at any torus size. -/
theorem uvSectionS8ShortSpatialLeg_tsum_le (T : RGTorusShape) {c sc : ℝ}
    (hc : 0 < c) (hsc : 0 < sc) :
    (∑' x, uvSectionS8ShortSpatialLeg T c sc x) ≤
      ENNReal.ofReal (2 * ∑' z : Pt, Real.exp (-c * Real.sqrt (sc * firstIntegrationLatticeLength z))) := by
  classical
  let o := torusFirstStepModeCoordinates ∘ uvSectionOwners T 0
  let f (z : Pt) := Real.exp (-c * Real.sqrt (sc * firstIntegrationLatticeLength z))
  have hInject : Function.Injective o := by
    intro x y hxy
    have h := (torusFirstStepModeCoordinates).injective hxy
    change uvSectionOwners T 0 x = uvSectionOwners T 0 y at h
    rw [← physicalT3_uvMatchedSiteLift_project T 0 x, ← physicalT3_uvMatchedSiteLift_project T 0 y]
    exact congrArg (fun x : HexCoord => (x : X[T])) h
  have hf : Summable f := by
    simpa only [f, Real.sqrt_mul hsc.le, neg_mul, mul_assoc] using
      summable_exp_neg_mul_sqrt_latticeLength (mul_pos hc (Real.sqrt_pos.2 hsc))
  have hMass : (∑ x : X[T], f (o x)) ≤ ∑' z : Pt, f z := by
    rw [← Finset.sum_image hInject.injOn]
    exact hf.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
  have hLeg (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      uvSectionS8ShortSpatialLeg T c sc x = ENNReal.ofReal (f (o x.1)) := by
    have h := uvSection_modeNorm_eq (uvSectionOwners T 0 x.1) 0
    simp only [map_zero, sub_zero] at h
    simp only [uvSectionS8ShortSpatialLeg, f, o, Function.comp_apply, uvSectionOwnerDist,
      sub_zero, firstIntegrationLatticeLength]
    rw [h]
  rw [tsum_fintype]
  simp only [hLeg]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change (∑ x : X[T] × Bool, f (o x.1)) ≤ 2 * ∑' z : Pt, f z
  rw [show rgBerezinVertexFintype T = instFintypeProd (X[T]) Bool from Subsingleton.elim _ _]
  calc
    _ = ∑ x : X[T], ∑ _ : Bool, f (o x) := Fintype.sum_prod_type (fun x : X[T] × Bool => f (o x.1))
    _ = 2 * ∑ x : X[T], f (o x) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
        ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (by norm_num)

/-- A short permutation spends its intact and covariance prices against
the defect and principal receiver at the same inverse pin. -/
theorem uvSectionS8ShortPermutation_zeroChart_enorm_le_of_comparisons
    (d : UVSectionS8PhysicalDatum F P β) {ρ θ : ℝ} (hρ : 0 < ρ)
    (C₀ : Matrix (Fin (Fintype.card X[d.T])) (Fin (Fintype.card X[d.T])) ℂ)
    (R : (j : FiniteVolumeJetIndex Γ[d.T]) →
      (Fin (Fintype.card X[d.T]) × Fin 2) → Fin (j.1 + 2) → ℂ)
    {k : ℕ} (z : UVSmallTupleCarrier F d.T k)
    (σ : Equiv.Perm (Fin (z.2.val.degree - 2 + 2))) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (root : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → ℂ)
    (free : (Fin (Fintype.card X[d.T]) × Fin 2) → JetLeg → Q[d.T] → ℂ)
    {A defectCap covarianceCap pinCap decay : ℝ} (hA : 1 ≤ A)
    (hDefectCap : 0 ≤ defectCap) (hCovCap : 0 ≤ covarianceCap) (hPinCap : 0 ≤ pinCap)
    (hDecay : 0 ≤ decay) (hθ : ρ * Real.sqrt (s.val / 2) * A ≤ θ) (activity leg : ℝ≥0∞) :
    let n := z.2.val.degree - 2
    let h := uvSmallTupleToField z
    let O := P.O d.i d.y
    let D := physicalNativeShellChart (movingNativeChart O)
    let C := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i) d.receivingRadius d.G.sites 0
    let B C' := physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist C'
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let weight (α : JetLeg) := (s.val / 2) ^ α.2.order
    let native (p : Fin (Fintype.card X[d.T]) × Fin 2) (α : JetLeg) (x : Q[d.T]) :=
      (if p.2 = 0 then v else v⁻¹) *
        uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p (α, x)
    (∀ j p, (if p.2 = 0 then u else u⁻¹) * R j p 0 = root p (j.2.1 0)) →
    (∀ j p (q : Fin (j.1 + 1)),
      (if p.2 = 0 then u else u⁻¹) * R j p q.succ = free p (j.2.1 q.succ) (j.2.2 q)) →
    (∀ p α x, native p α x / finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist D) α.1 x = free p α x) →
    (∀ p, (∑ x : JetLeg × Q[d.T], weight x.1 * ‖free p x.1 x.2‖) ≤ A) →
    (e : n + 2 = physicalT3OuterEmittedDegree h.val) →
    let p := physicalT3OuterEmittingLabel h.val (Fin.cast e (σ.symm 0))
    ((uvSectionFieldLength F d.hT 0 σ h).any (fun L => decide (L < vacuumTreeSystole d.T / 4)) = true →
      ‖B C‖ₑ ≤ activity ∧ ‖B C - B C₀‖ₑ ≤ ENNReal.ofReal (covarianceCap * decay) * activity ∧
      ENNReal.ofReal (∑ α, weight α * ‖native p α 0 - root p α‖) ≤
        ENNReal.ofReal (defectCap * decay) * leg ∧
      ENNReal.ofReal (∑ α, weight α * ‖root p α‖) ≤ ENNReal.ofReal pinCap * leg) →
    ENNReal.ofReal ((s.val / 2) ^ 2 * ((n + 2).factorial : ℝ) *
      uvSectionS8ShortPermutationLimitMass d 0 ρ C₀ R z σ) ≤
      ENNReal.ofReal (θ ^ (n + 2) * (defectCap + covarianceCap * pinCap) * decay) * (activity * leg) := by
  intro n h O D C B weight native hRoot hFree hNative hMass e p hPrices
  have hChart := uvSectionS8ShortPermutationLimitMass_le_receiverSums d hρ C₀ R z σ hu hv root free
    hRoot hFree (fun p α x => by simpa only [native, mul_div_assoc] using hNative p α x) e
  let short := (uvSectionFieldLength F d.hT 0 σ h).any (fun L => decide (L < vacuumTreeSystole d.T / 4))
  have hw (α : JetLeg) : 0 ≤ weight α := pow_nonneg (half_pos s.property).le _
  by_cases hshort : short = true
  · have hb := hPrices hshort
    have hChart' : (s.val / 2) ^ 2 * ((n + 2).factorial : ℝ) *
        uvSectionS8ShortPermutationLimitMass d 0 ρ C₀ R z σ ≤
        (ρ * Real.sqrt (s.val / 2)) ^ (n + 2) *
        ((‖B C‖ * (∑ α, weight α * ‖native p α 0 - root p α‖) +
          ‖B C - B C₀‖ * (∑ α, weight α * ‖root p α‖)) *
          ∏ q : Fin (n + 1), ∑ x : JetLeg × Q[d.T],
            weight x.1 * ‖free (physicalT3OuterEmittingLabel h.val (Fin.cast e (σ.symm q.succ))) x.1 x.2‖) := by
      change _ ≤ (if short = true then _ else 0) at hChart
      rw [ite_eq_left hshort] at hChart
      exact hChart
    have hColsNonneg : 0 ≤ ∏ q : Fin (n + 1), ∑ x : JetLeg × Q[d.T],
        weight x.1 * ‖free (physicalT3OuterEmittingLabel h.val (Fin.cast e (σ.symm q.succ))) x.1 x.2‖ :=
      Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun x _ => mul_nonneg (hw x.1) (norm_nonneg _)
    have hCols : (∏ q : Fin (n + 1), ∑ x : JetLeg × Q[d.T],
        weight x.1 * ‖free (physicalT3OuterEmittingLabel h.val (Fin.cast e (σ.symm q.succ))) x.1 x.2‖) ≤
        A ^ (n + 1) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (n + 1))))
          (fun _ _ => Finset.sum_nonneg fun x _ => mul_nonneg (hw x.1) (norm_nonneg _))
          (fun q _ => hMass (physicalT3OuterEmittingLabel h.val (Fin.cast e (σ.symm q.succ))))
    exact uvSectionS8Short_scaledMass_enorm_le_of_receiverPrices (mul_nonneg hρ.le (Real.sqrt_nonneg _))
      hColsNonneg (norm_nonneg _) (norm_nonneg _)
      (Finset.sum_nonneg fun α _ => mul_nonneg (hw α) (norm_nonneg _))
      (Finset.sum_nonneg fun α _ => mul_nonneg (hw α) (norm_nonneg _))
      hDefectCap hCovCap hPinCap hDecay hA hθ hChart' hCols
      (by simpa only [ofReal_norm] using hb.1) (by simpa only [ofReal_norm] using hb.2.1) hb.2.2.1 hb.2.2.2
  · change _ ≤ (if short = true then _ else 0) at hChart
    rw [ite_eq_right hshort] at hChart
    rw [ENNReal.ofReal_eq_zero.mpr hChart]
    exact zero_le

/-- The spatial price of the tuple's emitter at the inverse pin is the
price of the corresponding physical receiving label. -/
theorem uvSectionS8ShortSpatialLeg_emitter
    {T : RGTorusShape} {k n : ℕ} (z : UVSmallTupleCarrier F T k)
    (σ : Equiv.Perm (Fin (n + 2))) (e : n + 2 = z.2.val.degree) (c sc : ℝ) :
    let h := uvSmallTupleToField z
    let p := physicalT3OuterEmittingLabel h.val
      (Fin.cast (e.trans (uvSmallTupleToField_degree z).symm) (σ.symm 0))
    let owner := torusFirstStepModeCoordinates (uvSectionOwners T 0 (rgBerezinCoordinateIndex T p.1))
    uvSectionS8ShortSpatialLeg T c sc (z.2.val.emitter (uvSlotOfDegree n (σ.symm 0) z)).2 =
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (sc * momentumNorm (rgIntegerDisplacement owner)))) := by
  classical
  intro h p owner
  have hslot : uvSlotOfDegree n (σ.symm 0) z = Fin.cast e (σ.symm 0) :=
    Fin.ext (uvSlotOfDegree_val (σ.symm 0) z e.symm)
  have hpin : (z.2.val.emitter (Fin.cast e (σ.symm 0))).2.1 = rgBerezinCoordinateIndex T p.1 := rfl
  have hmode := uvSection_modeNorm_eq (uvSectionOwners T 0 (rgBerezinCoordinateIndex T p.1)) 0
  simp only [map_zero, sub_zero] at hmode
  rw [hslot, uvSectionS8ShortSpatialLeg, hpin, uvSectionOwnerDist, sub_zero]
  rw [← hmode]
  rfl

/-- The corrected-shell cap supplies the defect price and the principal
root bound supplies the covariance price at that same emitter. -/
theorem uvSectionS8ShortRootPrices_le_of_memberCaps
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0)
    {M κ sc Ci Cg a c A J : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y))) κ sc Ci Cg)
    {ε : ConditionalRGDegreeParameter} {b' ρ δ Cg' Ci' Cg'' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε sc b' ρ δ Ci Cg' Ci' Cg'' Cp')
    (hCi' : 0 ≤ Ci') (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ : 0 ≤ J) (hsc : s.val / 2 ≤ 1)
    (hscale : (sourceFastSetup (P.fast d.i) d.y).s0.val = sc)
    (hy : ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ sc)
    (hrate : (a + c) * Real.sqrt (s.val / 2) ≤ κ * Real.sqrt (sc / 2))
    (hExt : (a + c) * Real.sqrt (s.val / 2) ≤ P.C.externalExponent)
    (p : Fin (Fintype.card X[d.T]) × Fin 2) {u : ℂ} (hu : u ≠ 0) (root : JetLeg → ℂ)
    (hR : ∀ α : JetLeg, Tendsto (fun t =>
      uvSectionS8ShortImageReceiver d t ⟨0, fun _ => α, fun _ => 0⟩ p 0) 𝓕 (𝓝 (root α))) :
    let O := P.O d.i d.y
    let scale : ℂ := Real.sqrt P.C.scale
    let v := scale / u
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T p.1))
    let weight (α : JetLeg) := (s.val / 2) ^ α.2.order
    let rootLength := uvFieldPrincipalOutgoingLength (uvSectionOwners d.T 0) p 0
    let tail := Real.sqrt ((s.val / 2) * (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2)))
    let leg := Real.exp (-c * Real.sqrt ((s.val / 2) * momentumNorm (rgIntegerDisplacement owner)))
    let Mext := P.C.externalMass
    let B := (Fintype.card JetLeg : ℝ) * (Mext * 2 + Mext + J * (Mext * (2 * (Ci / sc))))
    let principal α := (if p.2 = 0 then scale else scale⁻¹) * root α
    let native α := (if p.2 = 0 then v else v⁻¹) *
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p (α, 0)
    u * (torusFirstStepModeGauge d.G.twist * scale⁻¹) =
      -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹) →
    u⁻¹ * scale = -(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ *
      torusFirstStepModeGauge d.G.twist)) →
    (∀ f m, ‖lastMode_compensatingJetCoefficient (sourceFastSetup (P.fast d.i) d.y) f m‖ ≤ J) →
    momentumNorm (rgIntegerDisplacement owner) ≤ vacuumTreeSystole d.T / 4 →
    (∑ α, ‖principal α‖ * weight α * Real.exp (c * Real.sqrt ((s.val / 2) * rootLength))) ≤ A →
    (∑ α, weight α * ‖native α - principal α‖) ≤ B * Real.exp (-a * tail) * leg ∧
    (∑ α, weight α * ‖principal α‖) ≤ A * leg := by
  intro O scale v owner weight rootLength tail leg Mext B principal native huW huB hComp hOwner hPlane
  have hCorr : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ sc Ci Cg := H
  have hProfiles := uvSectionS8ShortReceiverProfiles_weighted_of_memberCaps d H hCaps hCi' (add_nonneg ha hc)
    hscale hy hrate hExt
  have hA₀ : 0 ≤ Mext := P.C.externalMass_pos.le
  have hB₀ : 0 ≤ Mext * (2 * (Ci / sc)) :=
    mul_nonneg hA₀ (mul_nonneg (by norm_num) (div_nonneg H.line_pos.le H.scale_pos.le))
  have hDef (α : JetLeg) : ‖native α - principal α‖ ≤
      (Mext * 2 + Mext + J * (Mext * (2 * (Ci / sc)))) * Real.exp (-(a + c) * tail) :=
    uvSectionS8ShortRootDefect_le_of_weightedProfiles d hr hM hCorr H (add_nonneg ha hc)
      (mul_nonneg hA₀ (by norm_num)) hB₀ hA₀ hJ ⟨0, fun _ => α, fun _ => 0⟩ p hu (root α)
      (hR α) huW huB hOwner hProfiles.1.1 hProfiles.1.2 hProfiles.2.1 hProfiles.2.2 hComp
  exact uvSectionS8ShortRootSums_le_of_tail_and_plane_mass d p hc
    (add_nonneg (add_nonneg (mul_nonneg hA₀ (by norm_num)) hA₀) (mul_nonneg hJ hB₀))
    hsc native principal hOwner hDef hPlane

end TiltedIsing.Impl.RG.Packet3

