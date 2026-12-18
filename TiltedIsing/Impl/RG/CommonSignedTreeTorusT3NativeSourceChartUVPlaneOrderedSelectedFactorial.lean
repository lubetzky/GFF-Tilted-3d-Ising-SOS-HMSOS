-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneOrderedSeriesFactorial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarRooted
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedMass
import Mathlib.Tactic

/-! # Uniform caps for all source words of the bare planar field sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Matrix MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- Choose one source-order envelope for the bare native rows at both
cutoffs before the temperature, torus and twist. Every nonempty exterior coordinate uses the same root cap, with its
assignment factorial exposed. -/
theorem physicalFieldBarePlanar_orderedMass_of_chartMass_with_factorial
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C₀ : FirstStepFamilyConstants}
    (weight : ι → LiquidHoneycombWeights)
    (p G₀ m s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hp : 0 < p) (hG : 0 ≤ G₀) (hm : 0 ≤ m) (hsmall : m ≤ p/320)
    (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ u A L C : ℝ,
      0 < u ∧ 0 < A ∧ 0 < L ∧ 0 < C ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (S : LastModeMovingCoordinates T G.twist)
          (O : AdaptedInfraredCutoffData) (i : ι)
          (J : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀),
          J.weights = weight i →
          (∀ x, J.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
          FirstStepFamilyGramRepresentation J.covariance J.weights S.member (3*C₀.ordinaryMass) u W B →
          (∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
            (volume.prod volume)) →
          (∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
            (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
              ∂(volume.prod volume)) ≤ m) →
          (∀ j x, (∑' y, vacuumPlanarAbsorbedLine
            (physicalVacuumNativeLatticeRow S.family S.member O j) x y) ≤ ENNReal.ofReal G₀) →
          ∀ {n : ℕ} (word : Fin (n+1) → CoefficientRgEdge) (j : Fin 2),
          (∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2) →
          ∀ (out : Finset (Fin (2*G.modes))), out.Nonempty →
            let I := Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1)),
              Σ p : VacuumPlanarTuple T word owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
            let row (z : I) := physicalFieldBarePlanarCutoffRow D β ξ J.weights G S O word
              z.2.1 z.2.2.1 z.2.2.2 j out
            Summable (fun i => ‖row i‖) ∧
              (∑' i, ‖row i‖) ≤ A * L^(n+1) * ((out.card.factorial : ℝ) * (C / Real.sqrt s)^out.card) := by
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
  let σ := p/32
  let t := σ + 2*σ
  have ht : 0 < t := by dsimp [t,σ]; positivity
  have htp : t ≤ p/8 := by dsimp [t,σ]; linarith
  have hσ : 0 < σ := by dsimp [σ]; positivity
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
  let CE := max 5 (2 * Real.exp 1 / σ)
  let L₀ := (2 * max 1 σ⁻¹)/a
  have hCE : 0 < CE := (by norm_num : (0 : ℝ) < 5).trans_le (le_max_left _ _)
  have hL₀ : 0 < L₀ := div_pos (mul_pos (by norm_num)
    (zero_lt_one.trans_le (le_max_left _ _))) ha
  refine ⟨u,2*d,L₀,CE,hu,by positivity,hL₀,hCE,?_⟩
  filter_upwards [heps,hrad,hroot,hlarge] with β heps hrad hroot hlarge
  intro D hβ ξ hξ Q T hT G S O i J hw hj W B hGram hl hm' hline n word j hJet out hOut I row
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
    Q J S.member u m a p η hm ha.le hp W B hGram L (M i) hmargin hpack hsize ht.le htp
  let A (P : TorusFirstTreesPlanarInput) := ENNReal.ofReal (Real.exp (t * P.edges.card)) *
    ∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u m a c P
  have hA := hroot hβ ξ hξ A hpatt (fun e =>
    (hfree e).trans (ENNReal.ofReal_le_ofReal haCap'))
  have hLine := hline j
  have hReal (x : HexCoord) :
      (firstIntegrationSpatialWeight (0 * Real.sqrt s) x : ℂ) *
        physicalVacuumNativeLatticeRow S.family S.member O j x =
      physicalVacuumNativeLatticeRow S.family S.member O j x := by
    simp [firstIntegrationSpatialWeight]
  have hRes (P : TorusFirstTreesPlanarInput) :
      ENNReal.ofReal (Real.exp (σ*P.edges.card)) *
        ((∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u m a c P) *
          ENNReal.ofReal (Real.exp (0 * Real.sqrt (s * 0) + 2*σ*P.edges.card))) = A P := by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    dsimp only [A,t]
    simp only [zero_mul,zero_add,add_mul]
    ac_rfl
  have h := physicalFieldBarePlanarCutoff_weightedWordMass_of_rootedReserve_with_factorial
    Q G S O j J hj u W B hGram L (M i) m a hm ha ha₁ hdet (hl j) (hm' j)
    (fun _ => 0) (fun _ => le_rfl) (κ := 0) le_rfl hs hs₁ hσ hJet out hOut word
    hσ (by positivity : 0 < (p/4)/16) hd.le (ENNReal.ofReal G₀)
    (by simpa only [hReal] using hLine)
    (by simpa only [hRes] using hA) hbranch
  dsimp only at h
  simp only [zero_mul, Real.exp_zero, one_mul] at h
  refine ⟨h.1,h.2.trans_eq ?_⟩
  change 2*d*((out.card.factorial : ℝ) * CE^out.card / (Real.sqrt s)^out.card)*L₀^(n+1) = _
  rw [div_pow]
  ring

end TiltedIsing.Impl.RG.Packet3

