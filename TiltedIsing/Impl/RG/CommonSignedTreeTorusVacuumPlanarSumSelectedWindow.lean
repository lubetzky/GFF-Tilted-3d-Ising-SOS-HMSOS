-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumFatActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumThinActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedSmall
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
import TiltedIsing.Impl.RG.FirstSourcesSpatialWindow
import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceFatEnvelope
import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
import Mathlib.Tactic

/-! # The activity selection for nonzero planar window vacua -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge MeasureTheory Matrix Transfer Weak51
open scoped ENNReal Topology FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarSelectedWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- Forget the activity split while retaining the same original
interaction pattern or the same free physical edge. -/
@[expose] def vacuumPlanarOriginalOuterInput : FirstSourceCombinedInput → TorusFirstTreesPlanarInput
  | .inl p => .inl p.1
  | .inr e => .inr ⟨(blackVertex e.1, whiteVertex (honeycombNeighborCoord e.1 e.2)),
    (honeycomb_adj_black_iff _ _).mpr ⟨e.2,rfl⟩, rfl⟩

/-- The reflected outer-coefficient window and the original site
window restrict exactly the same complete endpoint. -/
theorem vacuumPlanarOuterPatch_fits_iff
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (P : FirstSourceCombinedInput)
    (window : Finset HexVertex) :
    firstTreePatchSupport (firstSourceCombinedData L M P).2.2 ⊆
      window.image firstTreePatchVertexEquiv ↔
      (vacuumPlanarOriginalOuterInput P).support ⊆ window := by
  rw [firstSourceCombinedPattern_support,
    Finset.image_subset_image_iff firstTreePatchVertexEquiv.injective]
  cases P with
  | inl p => rfl
  | inr e =>
    rw [show firstSourceCombinedPattern (.inr e) = firstSourceFreePattern e from rfl,
      firstSourceFreePattern_support]
    rfl

/-- At the chart with its absorbed Gram and line reserves,
every original finite site window has nonzero unmarked moments at
both cutoffs. The same packing, activity and temperature threshold
work for every window. Each window has its own site coordinates. -/
theorem physicalVacuumPlanarWindow_base_ne_zero_of_chartMass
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
        ∀ (window : Finset HexVertex) (n : ℕ) (site : Fin n → HexCoord) (loc : HexVertex → Fin n),
        (∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1) →
        let f := physicalVacuumNativeLatticeRow S.family S.member O
        let C (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun i l => f j (site i - site l)
        let X := ∑ P ∈ vacuumPlanarWindowInputs window, vacuumPlanarWindowInput loc
          (fun P => vacuumPlanarAllocatedAmplitude D β ξ J.weights P []) P
        ∀ j, gaussianCovarianceFunctional (C j) (NormedSpace.exp X) ≠ 0 := by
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
  intro D hβ ξ hξ Q T y S O i J hw hj W B hGram hl hm' hline window n site loc hsite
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
  apply physicalVacuumPlanarWindow_base_ne_zero_of_rootedActivity Q S O J hj u W B hGram L (M i)
    m a hm ha.le hdet hl hm' window site loc hsite
  intro j x _
  refine ne_top_of_le_ne_top (hroot hβ ξ hξ activity
    (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j))
    hpatt hf (hline j) x) ?_
  exact firstSourcePatternSeries_mono_activity _ _ _ _
    (fun P => le_mul_of_one_le_right' (by simp)) x

/-- The same scale and Gram guards supply regular finite site windows
for both planar cutoffs before choosing a mesh. -/
theorem physicalVacuumPlanarWindow_base_ne_zero_of_supportBound_and_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ L : ℕ+, ∃ M : ι → Dimers.PlaneHoneycombMatching,
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
        ∀ (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
          (O : AdaptedInfraredCutoffData) (i : ι)
          (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
          K.weights = weight i →
          S.family.source.chart = kasteleynFamilyChart (weight i) →
          firstStepFamilyMovingSupportConstant S.family.source ≤ B →
          S.family.s₀ = s → S2PhysicalChart S.family S.member O →
          (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ (window : Finset HexVertex) (n : ℕ) (site : Fin n → HexCoord) (loc : HexVertex → Fin n),
          (∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1) →
          let f := physicalVacuumNativeLatticeRow S.family S.member O
          let C (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun i l => f j (site i - site l)
          let X := ∑ P ∈ vacuumPlanarWindowInputs window, vacuumPlanarWindowInput loc
            (fun P => vacuumPlanarAllocatedAmplitude D β ξ K.weights P []) P
          ∀ j, gaussianCovarianceFunctional (C j) (NormedSpace.exp X) ≠ 0 := by
  obtain ⟨cap,hcap,hchart⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound B p hB hp
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  obtain ⟨m,G,hm,hm',hG,hcaps⟩ := hchart C s hs
  obtain ⟨u,hu,L,M,habs⟩ := physicalVacuumPlanarWindow_base_ne_zero_of_chartMass
    F hexistence hparity (C₀ := C) weight p G m hp hG hm hm' hpressure
  refine ⟨L,M,?_⟩
  filter_upwards [habs] with β habs
  intro D hβ ξ hξ Q T y S O i K hw hc hB' hFs hO hK
  obtain ⟨hl,hmass,hline⟩ := hcaps (weight i) S.family S.member O K hc hB' hFs hO hK
  obtain ⟨W,B,hGram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu S.member
  exact habs hβ ξ hξ Q S O i K hw hK W B hGram hl hmass hline

end TiltedIsing.Impl.RG.Packet3

