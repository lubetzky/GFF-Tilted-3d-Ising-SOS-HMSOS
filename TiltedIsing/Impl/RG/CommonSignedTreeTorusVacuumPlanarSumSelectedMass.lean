-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumFatActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumThinActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedSmall
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOmittedMass
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceFatEnvelope
import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
import Mathlib.Tactic

/-! # The activity selection for the joint original planar vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Matrix Transfer Weak51
open scoped ENNReal Topology

/-- The complete original planar sum has an absolute majorant, and the
same holds jointly for its first-large-endpoint subfamily. The patch
packing, thin and fat rooted counts, free reserve and pressure margin
are chosen before temperature and the member. The line cap and local
Fourier mass concern the actual absorbed chart at both cutoffs. -/
theorem physicalVacuumBarePlanarCutoff_jointMass_of_chartMass
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C₀ : FirstStepFamilyConstants}
    (weight : ι → LiquidHoneycombWeights)
    (p G m : ℝ) (hp : 0 < p) (hG : 0 ≤ G) (hm : 0 ≤ m) (hsmall : m ≤ p/320)
    (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ u : ℝ, 0 < u ∧ ∃ L : ℕ+, ∃ M : ι → Dimers.PlaneHoneycombMatching,
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
      ∀ (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
        (O : AdaptedInfraredCutoffData) (i : ι)
        (J : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀),
        J.weights = (weight i) →
        (∀ x, J.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
        ∀ (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
        FirstStepFamilyGramRepresentation J.covariance J.weights S.member (3*C₀.ordinaryMass) u W B →
        (∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
          (volume.prod volume)) →
        (∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
          (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
            ∂(volume.prod volume)) ≤ m) →
        (∀ j x, (∑' y, vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)
          x y) ≤ ENNReal.ofReal G) →
        ∀ e : Fin 2 → CoefficientRgEdge,
        let I := Σ r, VacuumFullPlanarCutoffHistory T e r
        let H := Σ r, VacuumOmittedPlanarCutoffHistory D T e r
        (∃ bound : I → ℝ, Summable bound ∧ ∀ j (v : I),
          ‖physicalVacuumBarePlanarCutoffRow D β ξ J.weights S O e v.2.1 v.2.2.1 v.2.2.2 j‖ ≤ bound v) ∧
        Summable (fun v : Fin 2 × H => ‖physicalVacuumBarePlanarCutoffRow D β ξ J.weights S O e
          v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.1‖) := by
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
  let base := vacuumPlanarThinBase C₀ u m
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
  refine ⟨u,hu,L,M,?_⟩
  filter_upwards [heps,hrad,hroot,hlarge] with β heps hrad hroot hlarge
  intro D hβ ξ hξ Q T y S O i J hw hj W B hGram hl hm' hline e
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
      (u^2/2+10*m) + η*Real.log A ≤ -p/2 := by
    have hp' := hpressure i
    rw [hw]
    rw [hu₂]
    have he := heps.le.trans (min_le_right _ _)
    dsimp only [D] at *
    nlinarith only [hηeq,he,hp',hsmall,hp]
  have hdet : ∀ P c, vacuumPlanarSplitCoefficient Q J.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c P).2.2 J.weights).det ≠ 0 := by
    intro P c hn
    cases P with
    | inl P =>
      cases c
      · change (selectedPatchMatrix (firstTreeCanonicalInputData L (M i) (P,false)).2.2 J.weights).det ≠ 0
        rw [firstTreeCanonicalInputData_thin_matrix, det_one]
        exact one_ne_zero
      · have hP : Q.planarFatPart P ≠ 0 := by
          intro hz
          exact hn (by simp [vacuumPlanarSplitCoefficient, firstTreeCanonicalInputCoefficient, hz])
        exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (hpack P hP).1)
    | inr e =>
      have he : selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c (.inr e)).2.2 J.weights = 1 := by
        ext z w
        fin_cases z
        fin_cases w
        simp [selectedPatchMatrix, vacuumPlanarInputPatch]
      rw [he,det_one]
      exact one_ne_zero
  let activity P := ∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u m a c P
  have hpatt (P : RGPlanarPattern) : activity (.inl P) * (1 + ((rgPlanarPatternEdges P).card : ℝ≥0∞)) ≤
      firstTreeInputPatternActivity D β (2 * base) ξ (p/2) P := by
    unfold activity firstTreeInputPatternActivity
    rw [Fintype.sum_bool, add_mul, add_comm]
    exact add_le_add (vacuumPlanarSplitActivity_thin_le_of_gram Q J S.member u m a hm W B hGram L (M i) P)
      (vacuumPlanarSplitActivity_fat_le_of_packing Q J S.member u m a p η hm hp W B hGram L (M i) P
        hmargin (hpack P) (hsize P))
  have hf (e : VacuumPlanarFreeEdge) : activity (.inr e) * 2 ≤ ENNReal.ofReal aCap :=
    (vacuumPlanarSplitActivity_free_le_of_gram Q J S.member u m a hm ha.le W B hGram L (M i) e).trans
      (ENNReal.ofReal_le_ofReal haCap')
  exact physicalVacuumBarePlanarCutoff_jointMass_of_splitActivity Q S O J hj u W B hGram L (M i)
    m a hm ha ha₁ hdet hl hm' e (fun j =>
      hroot hβ ξ hξ activity (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j))
        hpatt hf (hline j) (blackVertex (e 0).1))

end TiltedIsing.Impl.RG.Packet3

