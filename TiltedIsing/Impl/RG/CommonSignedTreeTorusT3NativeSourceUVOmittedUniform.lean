-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVOmittedSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional

import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarRooted
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
import Mathlib.Tactic

/-! # Uniform rooted bounds for the omitted planar endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Matrix MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- Uniform reserved activities for the absolute omitted mass at a single
cutoff. The size factor is charged once to the first omitted endpoint. -/
theorem physicalT3_nativeUV_omittedCutoff_jointMass_of_chartCaps
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C₀ : FirstStepFamilyConstants}
    (weight : ι → LiquidHoneycombWeights)
    (p G₀ m : ℝ) (hp : 0 < p) (hG : 0 ≤ G₀) (hm : 0 ≤ m) (hsmall : m ≤ p/320)
    (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ u a d : ℝ,
      0 < u ∧ 0 < a ∧ a ≤ 1 ∧ 0 < d ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
          (O : AdaptedInfraredCutoffData) (_r : ℝ) (i : ι)
          (J : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀),
          J.weights = weight i → cut.cutoff.weights = J.weights →
          (∀ x, J.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
          FirstStepFamilyGramRepresentation J.covariance J.weights S.member (3*C₀.ordinaryMass) u W B →
          (∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
            (volume.prod volume)) →
          (∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
            (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
              ∂(volume.prod volume)) ≤ m) →
          (∀ j x, (∑' y, vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)
            x y) ≤ ENNReal.ofReal G₀) →
          ∀ {E : Finset CoefficientRgEdge} {n : ℕ} (word : Fin (n+1) → E) (j : Fin 2),
            let I (k : ℕ) (owner : Fin (n+1) → Fin (k+1)) :=
              VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner
            let row (z : Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) :=
              physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ word)
                z.2.1 z.2.2.1 z.2.2.2.1 j
            let g := min D.cstar (18*D.shapeConstant)⁻¹
            Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤
              2 * (d * Real.exp (-(p/16)*g*(T.scale : ℝ))) * (2 * (max 1 (p/16)⁻¹ / a))^(n+1) := by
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
  let t := p/8
  let σ := p/16
  have ht : 0 < t := by dsimp [t]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have htt : σ + σ = t := by dsimp [σ,t]; ring
  obtain ⟨d,aCap,hd,haCap,hbranch,hroot⟩ :=
    vacuumTreeSplit_planarRootedActivity_eventually_of_packetOneEnvelopes F
      (2*base*Real.exp t) (p/4) G₀ (by positivity) (by positivity) hG
  let a := min 1 (aCap / (Real.exp t * base))
  have hbase' : 0 < Real.exp t * base := mul_pos (Real.exp_pos _) hbase
  have ha : 0 < a := lt_min one_pos (div_pos haCap hbase')
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haCap' : Real.exp t * a * base ≤ aCap := by
    have h := (le_div_iff₀ hbase').mp (min_le_right 1 (aCap/(Real.exp t*base)))
    simpa only [mul_right_comm a, mul_left_comm, mul_comm, mul_assoc] using h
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
  refine ⟨u,a,d,hu,ha,ha₁,hd,?_⟩
  filter_upwards [heps,hrad,hroot,hlarge] with β heps hrad hroot hlarge
  intro D hβ ξ hξ Q T hT G cut S O r i J hw hweight hj W B hGram hl hm' hline E n word j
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
  obtain ⟨hpatt,hfree⟩ := vacuumPlanarSplitActivity_withSizeReserve_le_of_gram_and_packing
    Q J S.member u m a p η hm ha.le hp W B hGram L (M i) hmargin hpack hsize ht.le (by rfl : t ≤ p/8)
  let A (P : TorusFirstTreesPlanarInput) := ENNReal.ofReal (Real.exp (t * P.edges.card)) *
    ∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u m a c P
  have hA := hroot hβ ξ hξ A hpatt (fun e =>
    (hfree e).trans (ENNReal.ofReal_le_ofReal haCap'))
  have hweight' (P : TorusFirstTreesPlanarInput) :
      ENNReal.ofReal (Real.exp (σ * P.edges.card)) *
        (ENNReal.ofReal (Real.exp (σ * P.edges.card)) *
          ∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u m a c P) = A P := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← add_mul, htt]
  exact physicalT3_nativeUV_omittedCutoff_jointMass_of_rootedActivity Q hT cut S O j
    J hj hweight u W B hGram L (M i) m a hm ha ha₁ hdet (hl j) (hm' j) hσ.le hσ
    (by positivity : 0 < (p/4)/16) (ENNReal.ofReal G₀) d hd.le (hline j)
    (by intro x; simpa only [hweight'] using hA x) hbranch word

/-- Select the chart, radius and common winding rate for the full
single-cutoff omitted series before temperature and source order. -/
theorem physicalT3_nativeUV_omittedCutoff_jointMass_of_supportBound_and_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ L d c : ℝ, 0 < L ∧ 0 < d ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
          (O : AdaptedInfraredCutoffData) (_r : ℝ) (i : ι)
          (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
          K.weights = weight i → cut.cutoff.weights = K.weights →
          S.family.source.chart = kasteleynFamilyChart (weight i) →
          firstStepFamilyMovingSupportConstant S.family.source ≤ B →
          S.family.s₀ = s → S2PhysicalChart S.family S.member O →
          (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ {E : Finset CoefficientRgEdge} {n : ℕ} (word : Fin (n+1) → E) (j : Fin 2),
            let I (k : ℕ) (owner : Fin (n+1) → Fin (k+1)) :=
              VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner
            let row (z : Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)), I k owner) :=
              physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ word)
                z.2.1 z.2.2.1 z.2.2.2.1 j
            Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤
              (2*d) * L^(n+1) * Real.exp (-c * Real.sqrt ((T.scale : ℝ)*(s.val/2))) := by
  obtain ⟨cap,hcap,hchart⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound B p hB hp
  obtain ⟨c,hc,hRate⟩ := vacuumTreeSplit_endpointSizeRate_common F (div_pos hp (by norm_num : (0 : ℝ) < 16))
  refine ⟨min cap 1,lt_min hcap one_pos,?_⟩
  intro C s hs
  obtain ⟨m,G₀,hm,hm',hG,hcaps⟩ := hchart C s (hs.trans (min_le_left _ _))
  obtain ⟨u,a,d,hu,ha,_,hd,habs⟩ := physicalT3_nativeUV_omittedCutoff_jointMass_of_chartCaps
    F hexistence hparity (C₀ := C) weight p G₀ m hp hG hm hm' hpressure
  let L := 2 * (max 1 (p/16)⁻¹ / a)
  have hL : 0 < L := mul_pos (by norm_num) (div_pos (zero_lt_one.trans_le (le_max_left _ _)) ha)
  refine ⟨L,d,c,hL,hd,hc,?_⟩
  filter_upwards [habs] with β habs
  intro D hβ ξ hξ Q T hT G cut S O r i K hw hweight hc' hB' hFs hO hK E n word j I row
  obtain ⟨hl,hmass,hline⟩ := hcaps (weight i) S.family S.member O K hc' hB' hFs hO hK
  obtain ⟨W,B,hGram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu S.member
  have h := habs hβ ξ hξ Q hT G cut S O r i K hw hweight hK W B hGram hl hmass hline word j
  refine ⟨h.1, h.2.trans ?_⟩
  have hN : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs₁ : s.val / 2 ≤ 1 := by linarith [hs.trans (min_le_right cap 1)]
  have hrate := hRate β hβ T hN (s.val / 2) (half_pos s.property).le hs₁
  calc
    _ = (2*d) * L^(n+1) * Real.exp (-(p/16)*min D.cstar (18*D.shapeConstant)⁻¹*(T.scale : ℝ)) := by
      dsimp only [L]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate (by positivity)

end TiltedIsing.Impl.RG.Packet3

