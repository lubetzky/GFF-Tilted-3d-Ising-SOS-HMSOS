-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarRooted
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedMass
import Mathlib.Tactic

/-! # Uniform rooted caps for the long-plane rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Matrix MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- Choose the long-plane size reserve, rooted activity and source radius
before the member, torus and twist, for both absorbed cutoffs. -/
theorem physicalVacuumTreeSplit_longPlane_allocated_mass_of_chartMass
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C₀ : FirstStepFamilyConstants}
    (weight : ι → LiquidHoneycombWeights)
    (p G₀ m s c : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hc : 0 < c) (hcp : c ≤ p/32) (hp : 0 < p) (hG : 0 ≤ G₀) (hm : 0 ≤ m) (hsmall : m ≤ p/320)
    (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ u a d : ℝ,
      0 < u ∧ 0 < a ∧ a ≤ 1 ∧ 0 < d ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
          (O : AdaptedInfraredCutoffData) (r : ℝ) (i : ι)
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
          (∀ j x, (∑' y, vacuumPlanarAbsorbedLine (fun z =>
            (firstIntegrationSpatialWeight (c*Real.sqrt s) z : ℂ) *
              physicalVacuumNativeLatticeRow S.family S.member O j z) x y) ≤ ENNReal.ofReal G₀) →
          ∀ {E : Finset CoefficientRgEdge} {n k : ℕ} (word : Fin (n+1) → E)
            (owner : Fin (n+1) → Fin (k+1)) (j : Fin 2),
            let A := VacuumRegularTorusAllocatedTuple D T word owner
            let I := Σ (p : A) (h : VacuumTorusTupleHistory p.val),
              let a : VacuumRegularAllocatedHistory D T (k := k+1) word := ⟨owner,p,h⟩
              {v : a.Lifts hT // vacuumTreeSystole T / 4 ≤ a.treeLength hT v}
            let row (i : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
              (.longPlane j ⟨owner,i.1,i.2.1⟩ i.2.2.val i.2.2.property)
            let decay := Real.exp (-(c * Real.sqrt (1 / (24*max 1 F.shapeConstant))) *
                Real.sqrt ((T.scale : ℝ)*s))
            (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (decay / a^(n+1)) *
              (ENNReal.ofReal d * (1/4)^k *
                ENNReal.ofReal ((p/16)⁻¹ ^ n * sourceAllocationFactor owner)) := by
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
  let σ := p/16
  let t := σ + 2*c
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
  refine ⟨u,a,d,hu,ha,ha₁,hd,?_⟩
  filter_upwards [heps,hrad,hroot,hlarge] with β heps hrad hroot hlarge
  intro D hβ ξ hξ Q T hT G cut S O r i J hw hweight hj W B hGram hl hm' hline E n k word owner j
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
  have hshape : D.shapeConstant ≤ max 1 F.shapeConstant :=
    (F.shapeConstant_bound β hβ).trans (le_max_right _ _)
  have h := physicalVacuumTreeSplit_longPlane_allocated_mass_of_rootedActivity Q hT G cut S O r j
    J hweight hj u W B hGram L (M i) m a hm ha ha₁ hdet (hl j) (hm' j)
    word owner hs hs₁ hshape hc.le hσ (by positivity : 0 < (p/4)/16)
    (ENNReal.ofReal G₀) (ENNReal.ofReal d) (hline j) hA hbranch
  dsimp only at h
  convert h using 4 <;> ring
/-- The common chart supplies the weighted absorbed line,
pressure and Fourier mass caps for the long-plane sum. -/
theorem physicalVacuumTreeSplit_longPlane_allocated_mass_of_supportBound_and_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ a d c : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < d ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
          (O : AdaptedInfraredCutoffData) (r : ℝ) (i : ι)
          (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
          K.weights = weight i → cut.cutoff.weights = K.weights →
          S.family.source.chart = kasteleynFamilyChart (weight i) →
          firstStepFamilyMovingSupportConstant S.family.source ≤ B →
          S.family.s₀ = s → S2PhysicalChart S.family S.member O →
          (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ {E : Finset CoefficientRgEdge} {n k : ℕ} (word : Fin (n+1) → E)
            (owner : Fin (n+1) → Fin (k+1)) (j : Fin 2),
            let A := VacuumRegularTorusAllocatedTuple D T word owner
            let I := Σ (p : A) (h : VacuumTorusTupleHistory p.val),
              let a : VacuumRegularAllocatedHistory D T (k := k+1) word := ⟨owner,p,h⟩
              {v : a.Lifts hT // vacuumTreeSystole T / 4 ≤ a.treeLength hT v}
            let row (i : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
              (.longPlane j ⟨owner,i.1,i.2.1⟩ i.2.2.val i.2.2.property)
            (∑' i, ENNReal.ofReal ‖row i‖) ≤
              ENNReal.ofReal (Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s.val)) / a^(n+1)) *
                (ENNReal.ofReal d * (1/4)^k *
                  ENNReal.ofReal ((p/16)⁻¹ ^ n * sourceAllocationFactor owner)) := by
  obtain ⟨cap₁,hcap₁,hchart⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound B p hB hp
  obtain ⟨cap₂,hcap₂,hweighted⟩ := physicalVacuumNativeLatticeRows_weightedMass_of_supportBound B hB
  let cap := min (min cap₁ cap₂) 1
  refine ⟨cap,lt_min (lt_min hcap₁ hcap₂) one_pos,?_⟩
  intro C s hs
  have hs₁ : s.val ≤ 1 := hs.trans (min_le_right _ _)
  obtain ⟨m,_,hm,hm',_,hcaps⟩ := hchart C s (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨b,M,hb,hM,hrows⟩ := hweighted C s (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  let c₀ := min b (p/32)
  have hc₀ : 0 < c₀ := lt_min hb (by positivity)
  have hcs : c₀ * Real.sqrt s.val ≤ b := (mul_le_of_le_one_right hc₀.le
    (Real.sqrt_le_one.mpr hs₁)).trans (min_le_left _ _)
  let c := c₀ * Real.sqrt (1 / (24 * max 1 F.shapeConstant))
  have hc : 0 < c := mul_pos hc₀ (Real.sqrt_pos.mpr (by positivity))
  let G₀ := 8 * Real.exp 2 * M
  obtain ⟨u,a,d,hu,ha,ha₁,hd,habs⟩ := physicalVacuumTreeSplit_longPlane_allocated_mass_of_chartMass
    F hexistence hparity (C₀ := C) weight p G₀ m s.val c₀ s.property.le hs₁ hc₀ (min_le_right _ _)
    hp (by positivity) hm hm' hpressure
  refine ⟨a,d,c,ha,ha₁,hd,hc,?_⟩
  filter_upwards [habs] with β habs
  intro D hβ ξ hξ Q T hT G cut S O r i K hw hweight hchart' hB' hFs hO hK E n k word owner j
  obtain ⟨hl,hmass,_⟩ := hcaps (weight i) S.family S.member O K hchart' hB' hFs hO hK
  obtain ⟨W,B,hGram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu S.member
  exact habs hβ ξ hξ Q hT G cut S O r i K hw hweight hK W B hGram hl hmass
    (fun j x => by
      obtain ⟨hrow,hle⟩ := hrows (weight i) S.family S.member O K hchart' hB' hFs hO hK j
      exact vacuumPlanarAbsorbedWeightedLine_row_le _ hcs hrow hle x) word owner j

end TiltedIsing.Impl.RG.Packet3

