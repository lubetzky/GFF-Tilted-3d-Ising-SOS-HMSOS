-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBareWindowControls
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVOuterScalar
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBareWindowControls
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVFastWindowMass
import TiltedIsing.Impl.RG.FirstSourcesSpatialWindow
import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceFatEnvelope
import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import Mathlib.Tactic

/-! # Rooted activity on the original moving fast covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Matrix Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

/-- The fast-window BBF series has its rooted reserve uniformly on a
compact pressure-certified weight family. The fast spatial row is
controlled by the common first-integration envelope, and the auxiliary
packing used for the majorant is chosen before temperature. -/
theorem physicalT3_nativeUV_fastRootedActivity_of_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C₀ : FirstStepFamilyConstants}
    (weight : ι → LiquidHoneycombWeights)
    (p : ℝ) (hp : 0 < p)
    (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ u a : ℝ, 0 < u ∧ 0 < a ∧ ∃ L : ℕ+, ∃ M : ι → Dimers.PlaneHoneycombMatching,
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
      ∀ (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
        (i : ι)
        (J : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀),
        J.weights = (weight i) →
        (∀ x, J.covariance.kernel S.member x =
          dressedSourceFastSpatialMatrixElement S.family S.member x) →
        ∀ (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
        FirstStepFamilyGramRepresentation J.covariance J.weights S.member (3*C₀.ordinaryMass) u W B →
        (∀ P c, vacuumPlanarSplitCoefficient Q J.weights c P ≠ 0 →
          (selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c P).2.2 J.weights).det ≠ 0) ∧
        ∀ x, firstTreePatternSeries TorusFirstTreesPlanarInput.support
          (fun P => 2 * ∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u 0 a c P)
          (vacuumPlanarAbsorbedLine (dressedSourceFastSpatialMatrixElement S.family S.member)) x ≠ ⊤ := by
  classical
  let u := Real.sqrt (p/16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u^2 = p/16 := Real.sq_sqrt (by positivity)
  let A := max 1 ((3*C₀.ordinaryMass)/u)
  let η := p / (16*(1+Real.log A))
  have hlog : 0 ≤ Real.log A := Real.log_nonneg (le_max_left _ _)
  have hden : 0 < 16*(1+Real.log A) := by positivity
  have hη : 0 < η := div_pos hp hden
  have hηeq : η * (1+Real.log A) = p/16 := by dsimp [η]; field_simp
  obtain ⟨ε,R,L,hgain⟩ := firstIntegrationAnchoredFatGain_uniform_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η hη
  choose M hM using fun i => hgain (weight i)
  let G := 8 * Real.exp 2 * C₀.rowMass
  have hG : 0 ≤ G := by dsimp [G]; positivity [C₀.rowMass_pos]
  let base := vacuumPlanarThinBase C₀ u 0
  have hbase : 0 < base := mul_pos (Real.exp_pos _) ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _))
  obtain ⟨aCap,haCap,hroot⟩ := vacuumPlanar_rootedSeries_eventually_of_packetOneEnvelopes F
    (2 * base) (p/2) G (by positivity) (by positivity) hG
  let a := min 1 (aCap / (2 * base))
  have ha : 0 < a := lt_min one_pos (div_pos haCap (by positivity))
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haCap' : 2*(a * base) ≤ aCap := by
    have h := (le_div_iff₀ (show 0 < 2*base by positivity)).mp (min_le_right 1 (aCap/(2*base)))
    linarith
  have heps : ∀ᶠ β : ℝ in atTop, (F.slice β).epsilon β < min ε.val (p/32) :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property (by positivity))
  have hrad : ∀ᶠ β : ℝ in atTop, 2*R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  have hlarge : ∀ᶠ β : ℝ in atTop,
      Real.log (1 + (p/8)⁻¹) ≤ (p/8) * (F.bulkDiagonal.c₀ * Real.sqrt β) := by
    have hc : 0 < (p/8)*F.bulkDiagonal.c₀ := mul_pos (by positivity) F.bulkDiagonal.c₀_pos
    filter_upwards [(tendsto_atTop.1 Real.tendsto_sqrt_atTop)
      (Real.log (1+(p/8)⁻¹) / ((p/8)*F.bulkDiagonal.c₀))] with β hb
    rw [← mul_assoc]
    exact (div_le_iff₀' hc).mp hb
  refine ⟨u,a,hu,ha,L,M,?_⟩
  filter_upwards [heps,hrad,hroot,hlarge] with β heps hrad hroot hlarge
  intro D hβ ξ hξ Q T y S i J hw hFast W B hGram
  have hWeight x : 1 ≤ firstIntegrationTreeSpatialWeight C₀.rowExponent x :=
    Real.one_le_exp (mul_nonneg C₀.rowExponent_pos.le (Real.sqrt_nonneg _))
  let Frow x := ‖dressedSourceFastSpatialMatrixElement S.family S.member x‖
  have hdom x : Frow x ≤ firstIntegrationTreeSpatialWeight C₀.rowExponent x * J.envelope x :=
    ((congrArg norm (hFast x)).symm.le.trans (J.ordinary_le S.member x)).trans
      (le_mul_of_one_le_left (J.envelope_nonneg x) (hWeight x))
  have hsum : Summable Frow :=
    J.envelope_summable.of_nonneg_of_le (fun x => norm_nonneg _) hdom
  have htotal : ∑' x, Frow x ≤ C₀.rowMass :=
    (hsum.tsum_le_tsum hdom J.envelope_summable).trans J.envelope_mass
  have hline x : (∑' y, vacuumPlanarAbsorbedLine
      (dressedSourceFastSpatialMatrixElement S.family S.member) x y) ≤ ENNReal.ofReal G := by
    rw [vacuumPlanarAbsorbedLine_row_sum,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
    dsimp only [G]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.exp 2),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)), ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal htotal) bot_le
  have hpack (P : RGPlanarPattern) (hP : Q.planarFatPart P ≠ 0) :
      let S := (vacuumPlanarInputPatch L (M i) true (.inl P)).2.2
      Real.exp ((freeDimerPressure J.weights-η)*(rgPlanarPatternSize P : ℝ)) ≤
        ‖(selectedPatchMatrix S J.weights).det‖ ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ) := by
    have hf := firstNodePattern_isFat_of_fat D β hβ ξ hξ P (Q.planar_fat_support P hP)
      ε R (heps.le.trans (min_le_left _ _)) (by linarith)
    obtain ⟨n,t,S,heq,_,_,_,hd,_,hc⟩ := hM i (firstNodePattern P) hf
    rw [firstNodePattern_card] at hd hc
    let gain (J' : Σ n t, SelectedPatchSupport n t) : Prop :=
      Real.exp ((freeDimerPressure (weight i)-η)*(rgPlanarPatternSize P : ℝ)) ≤
        ‖(selectedPatchMatrix J'.2.2 (weight i)).det‖ ∧
      (Fintype.card J'.2.2.dual.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ)
    have h : gain ⟨n,t,S⟩ := ⟨hd,hc⟩
    dsimp only
    rw [hw]
    exact (congrArg gain heq).mp h
  have hsize (P : RGPlanarPattern) (hP : Q.planarFatPart P ≠ 0) :
      Real.log (1 + (p/8)⁻¹) ≤ (p/8)*(rgPlanarPatternSize P : ℝ) := by
    apply hlarge.trans
    exact mul_le_mul_of_nonneg_left
      ((F.bulkDiagonal.fatSize_lower β (F.bulkDiagonal_mem_betaRange hβ)).trans
        (D.planar_fat_size β hβ ξ hξ P (Q.planar_fat_support P hP))) (by positivity)
  have hmargin : 2*D.epsilon β - (freeDimerPressure J.weights-η) +
      (u^2/2+10*0) + η*Real.log A ≤ -p/2 := by
    have hp' := hpressure i
    rw [hw]
    rw [hu₂]
    have he := heps.le.trans (min_le_right _ _)
    dsimp only [D] at *
    nlinarith only [hηeq,he,hp',hp]
  have hdet := vacuumPlanarBareWindow_patchDet_ne_zero Q J.weights L (M i) η
    (fun P hP => (hpack P hP).1)
  let activity P := ∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u 0 a c P
  have hpatt (P : RGPlanarPattern) : activity (.inl P) * (1 + ((rgPlanarPatternEdges P).card : ℝ≥0∞)) ≤
      firstTreeInputPatternActivity D β (2 * base) ξ (p/2) P := by
    unfold activity firstTreeInputPatternActivity
    rw [Fintype.sum_bool, add_mul, add_comm]
    exact add_le_add (vacuumPlanarSplitActivity_thin_le_of_gram Q J S.member u 0 a (by norm_num) W B hGram L (M i) P)
      (vacuumPlanarSplitActivity_fat_le_of_packing Q J S.member u 0 a p η (by norm_num) hp W B hGram L (M i) P
        hmargin (hpack P) (hsize P))
  have hf (e : VacuumPlanarFreeEdge) : activity (.inr e) * 2 ≤ ENNReal.ofReal aCap :=
    (vacuumPlanarSplitActivity_free_le_of_gram Q J S.member u 0 a (by norm_num) ha.le W B hGram L (M i) e).trans
      (ENNReal.ofReal_le_ofReal haCap')
  refine ⟨hdet, fun x => ?_⟩
  let line := vacuumPlanarAbsorbedLine (dressedSourceFastSpatialMatrixElement S.family S.member)
  exact vacuumPlanarWindow_doubledActivity_rooted_ne_top activity line x
    (hroot hβ ξ hξ activity line hpatt hf hline x)

/-- On the selected moving first-step data, the fast based scalar converges
to the ultraviolet Taylor readout. The auxiliary Gram packing only bounds
the scalar series, so the limit uses the supplied bulk packing and sites. -/
theorem physicalT3_nativeUV_fastWindowTaylor_tendsto_of_externalInputs_and_markedNorm
    [LinearOrder FieldOccurrence] {Ξ ι : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (weight : ι → LiquidHoneycombWeights)
    (p : ℝ) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (i : ι)
        (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
      K.weights = weight i →
      (∀ x, K.covariance.kernel S.member x =
        dressedSourceFastSpatialMatrixElement S.family S.member x) →
      (∀ x, K.externalKernel S.member (-x) = K.externalKernel S.member x) →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        {q : ℕ} (e : Fin (q+1) → CoefficientRgEdge)
        (n : Finset HexVertex → ℕ) (loc : (W : Finset HexVertex) → HexVertex → Fin (n W))
        (s : (W : Finset HexVertex) → Fin (n W) → Pt),
      (∀ W x, x ∈ W → s W (loc W x) = torusFirstStepModeCoordinates x.1) →
      ∀ {R : ℝ}, 0 < R → (∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites S.member R J) →
      ∀ (a c : {x : ℝ // 0 < x}) (ρ : NNReal), 0 < ρ →
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites S.member) a c ρ < ⊤ →
      let J := Finset.univ.image e
      let label (j : Fin (q+1)) : J := ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      let fast (W : Finset HexVertex) : Matrix (Fin (n W)) (Fin (n W)) ℂ :=
        fun u v => K.covariance.kernel S.member (s W u - s W v)
      let Z W t := gaussianCovarianceFunctional (fast W)
        (allWordPlanarWindowPolynomial D β ξ K.weights e W (loc W) t)
      (∀ᶠ W in atTop, Z W 0 ≠ 0) ∧
      Tendsto (fun W => ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
        (fun t => Complex.log (Z W t / Z W 0)) 0 (allWordCoordinateDirection (q+1))) atTop
        (𝓝 (coefficientRgSourceTaylorReadout
          (coefficientRgFirstStepUltravioletSource (movingFirstStepBulkKernel Q K L M sites S.member) J)
          label)) := by
  obtain ⟨u, a₀, hu, ha₀, L₀, M₀, hRoot⟩ :=
    physicalT3_nativeUV_fastRootedActivity_of_externalInputs F hexistence hparity
      (C₀ := C) weight p hp hpressure
  filter_upwards [hRoot] with β hRoot
  intro D hβ ξ hξ Q T y S i K hw hFast hEven L M sites q e n loc s hSite R hR hSum a c ρ hρ
    hMarked J label fast Z
  obtain ⟨white, black, hGram, _⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu S.member
  obtain ⟨hDet, hRoot⟩ := hRoot hβ ξ hξ Q S i K hw hFast white black hGram
  apply physicalT3_nativeUV_fastWindowTaylor_tendsto_of_discMass_and_markedNorm
    Q K S.member hEven L M sites e n loc s hSite hR hSum a c ρ hρ hMarked
  filter_upwards with W
  have h := physicalT3_nativeUV_fastWindowLabelledMass_of_rootedActivity
    Q S K hFast u white black hGram L₀ (M₀ i) 0 a₀ (by norm_num) ha₀.le hDet
    e ha₀ W (s W) (loc W) (hSite W) (fun x _ => hRoot x)
  simp_rw [hFast]
  exact h

end TiltedIsing.Impl.RG.Packet3
