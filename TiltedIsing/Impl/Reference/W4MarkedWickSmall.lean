-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedWickClose
public import TiltedIsing.Impl.Reference.W4FirstShellConservedSmall
public import TiltedIsing.Impl.Reference.W4MarkedUntrimmedNeutral
public import TiltedIsing.Impl.Reference.W4MarkedFlavorNeutral
public import TiltedIsing.Impl.Reference.W4MarkedFlowExactSupportUniform
public import TiltedIsing.Impl.Reference.W4MarkedTrimDefectSmall
public import TiltedIsing.Impl.Reference.W4OutgoingDensityFloor
import Mathlib.Tactic

/-! # The Wick part of the untrimmed marked step on small members

Steiner-weight finiteness of the restricted rows (`steinerMass_map_fermionRestrict_lt_top`) and of
the combined plane seed (`packet7W4_combinedSeed_steiner_small`), the inputs of the history mass and
history integrability of `packet7W4MarkedWickLabelSum_of_sectorData`. -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The Steiner weight of the fermion restriction is at most the Steiner weight of the full point
tuple. -/
theorem steinerWeight_fermionRestrict_le {f : ℕ} (hf : 0 < f) (κ : ℝ) (hκ : 0 ≤ κ) (R : ℝ)
    (y : (Fin f ⊕ Fin 1) → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (R • fermionRestrict f 1 y) ≤
      referencePlanar_steinerWeight κ (R • y) := by
  classical
  unfold referencePlanar_steinerWeight
  refine ENNReal.ofReal_le_ofReal ?_
  unfold referenceUV_steinerTupleWeight
  refine referenceUV_steinerWeight_mono κ hκ ⟨R • y (Sum.inl ⟨0, hf⟩), ?_⟩ ?_
  · simp
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨k, rfl⟩ := hp
    rcases k with k | k
    · exact ⟨Sum.inl k, rfl⟩
    · exact k.elim0

/-- A finite Steiner mass of a one-source measure gives a finite Steiner mass of its scaled fermion
restriction. -/
theorem steinerMass_map_fermionRestrict_lt_top {f : ℕ} (hf : 0 < f) (κ : ℝ) (hκ : 0 ≤ κ)
    (R : ℝ) (c : ℂ) (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (h : ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation < ⊤) :
    ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂((c • μ).map (fermionRestrict f 1)).variation < ⊤ := by
  classical
  have : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, hf⟩⟩
  have hmeas : Measurable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ =>
      referencePlanar_steinerWeight κ (R • x)) :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
  have h1 : ((c • μ).map (fermionRestrict f 1)).variation ≤
      ((c • μ).variation).map (fermionRestrict f 1) := VectorMeasure.variation_map_le
  refine lt_of_le_of_lt (lintegral_mono' h1 le_rfl) ?_
  rw [lintegral_map hmeas (measurable_fermionRestrict f 1), VectorMeasure.variation_smul,
    lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) h
  have := steinerWeight_fermionRestrict_le hf κ hκ R y
  rwa [show (R • fermionRestrict f 1 y) = R • fermionRestrict f 1 y from rfl] at this

/-- The fermion restriction of a scalar multiple of the zero measure is zero. -/
theorem smul_map_fermionRestrict_zero {f : ℕ} (c : ℂ) :
    (c • (0 : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)).map (fermionRestrict f 1) = 0 := by
  have h0 : (c • (0 : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)) = 0 := by
    ext s hs
    simp
  rw [h0, VectorMeasure.map_zero]

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The depth-zero engineering scale is one. -/
theorem scale_zero_eq' : ((2 : ℝ) ^ 0)⁻¹ = 1 := by norm_num

/-- **Finite Steiner masses of the combined plane seed.**  For every member there are a spatial
exponent `κ₁` and a coupling radius, before the chart, such that for every chart, every coupling
below the radius and every `0 < κ ≤ κ₁`, every block of the combined plane seed (sector zero: the
ordinary seed words; sector one: the marked seed words) has finite Steiner mass at weight `κ`
and scale one. -/
theorem packet7W4_combinedSeed_steiner_small (P : VacuumPacketOneMember W support s b) :
    ∃ κ₁ r : ℝ, 0 < κ₁ ∧ 0 < r ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ (n : Fin 2) (l : (Packet7W1SelectedCombinedBase
          (packet7C3SelectedChart P i) 1).1 n),
        ∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ) ^ 0)⁻¹ • y)
          ∂((packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g 1
            (packet7W4OrdinaryZeroWords P i g)) n l).variation < ⊤ := by
  classical
  obtain ⟨dO, CO, κO, hdO, hCO, hκO, HO⟩ := packet7W4_exists_seedData_ordinaryZeroWords P 1 le_rfl
  obtain ⟨κ1, d1, hκ1, hd1, H1⟩ :=
    packet7W1SelectedCombinedPlaneSeed_sectorOne_planeMass_lt_top P 2 (by norm_num)
  refine ⟨min κO κ1, min dO d1, lt_min hκO hκ1, lt_min hdO hd1, ?_⟩
  intro i g hg κ hκ hκ₁
  have hgO : ‖g‖ < dO := hg.trans_le (min_le_left _ _)
  have hg1 : ‖g‖ ≤ d1 := (hg.trans_le (min_le_right _ _)).le
  have hκO' : κ ≤ κO := hκ₁.trans (min_le_left _ _)
  have hκ1' : κ ≤ κ1 := hκ₁.trans (min_le_right _ _)
  let D := packet7C3SelectedChart P i
  obtain ⟨seedT, hdata⟩ := HO i g hgO κ hκ hκO'
  have hM1 := H1 i g hg1 κ hκ1' (packet7W4OrdinaryZeroWords P i g)
  have hE0lt := hdata.2.2.1.trans_lt ENNReal.ofReal_lt_top
  have hE0lt' : nativeJetPlaneFamilyMass (m := 0)
      ((Packet7W1SelectedCombinedBase D 1).2.degree 0) κ 1 1 1
      ((Packet7W1SelectedCombinedBase D 1).2.directions 0)
      ((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) 0) < ⊤ :=
    hE0lt
  intro n
  refine Fin.cases (motive := fun n => ∀ l, ∫⁻ y, referencePlanar_steinerWeight κ
      (((2 : ℝ) ^ 0)⁻¹ • y)
      ∂((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) n l).variation
      < ⊤) ?_ (fun n' => ?_) n
  · intro l
    simpa [scale_zero_eq'] using scaledSteinerMass_lt_top_of_planeFamilyMass
      ((Packet7W1SelectedCombinedBase D 1).2.degree 0)
      ((Packet7W1SelectedCombinedBase D 1).2.directions 0)
      ((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) 0)
      κ 1 1 1 hκ.le one_pos one_pos
      (fun l => (Packet7W1SelectedCombinedBase D 1).2.positive 0 l) hE0lt'.ne l
  · have hn : n' = 0 := Fin.eq_zero n'
    subst hn
    intro l
    simpa [scale_zero_eq'] using markedFamilyMass_steiner_lt_top
      ((Packet7W1SelectedCombinedBase D 1).2.degree 1) κ 2 1 1 (by norm_num) one_pos
      ((Packet7W1SelectedCombinedBase D 1).2.directions 1)
      ((packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)) 1)
      hM1.ne l

/-- The derivative lists of the combined base have length at most two (they are empty). -/
theorem combinedBase_directions_length (G : AdaptedInfraredCutoffData) (n : Fin 2)
    (l : (Packet7W1SelectedCombinedBase G 1).1 n)
    (k : Fin ((Packet7W1SelectedCombinedBase G 1).2.degree n l)) :
    ((Packet7W1SelectedCombinedBase G 1).2.directions n l k).length ≤ 2 := by
  revert l k
  refine Fin.cases ?_ (fun j => ?_) n
  · intro l k
    exact Nat.zero_le 2
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    intro l k
    exact Nat.zero_le 2

/-- **The carry label sum of the normalized marked seed.**  Marked B1 for the unnormalized seed
`markedFlow … 1 0 = markedUVRaw` gives the plane label-sum invariant of the normalized seed `J` on
the carried rows of the untrimmed one-source family (the carry part of
`packet7W4_markedUntrimmedStep_of_wickLabelSum`, stated as an invariant). -/
theorem markedCarry_planeLeafSymbolInv (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hB1 : Packet7W4MarkedB1 P i g) :
    let D := packet7C3SelectedChart P i
    let B := Packet7W1SelectedCombinedBase D 1
    let b₀ := packet7C3ComplexOutgoingDensity D g 0 1
    let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
    let J := (markedUVRaw D g 1).normalize (nativeDivisor D g 0)
    PlaneLeafSymbolInv D (B.2.degree 1) (B.2.colors 1) (B.2.directions 1)
      (fun l => markedPush (nativePositionMarkedUntrimmedDegree B.2)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ) (Sum.inl l)) 0
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) J := by
  classical
  intro D B b₀ U J
  unfold PlaneLeafSymbolInv
  intro d β p hp hcons
  let ζ := nativeDivisor D g 0
  let c : ℕ → ℂ := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
  let M : (l : B.1 1) → VectorMeasure ((Fin (B.2.degree 1 l) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    fun l => (b₀ • U 1 l).map (fermionRestrict (B.2.degree 1 l) 1)
  have hfam : ∀ l : B.1 1,
      markedPush (nativePositionMarkedUntrimmedDegree B.2)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ) (Sum.inl l) =
      (ζ⁻¹ ^ (B.2.degree 1 l / 2)) • M l := by
    intro l
    change (b₀ • ((ζ⁻¹ ^ (B.2.degree 1 l / 2)) • U 1 l)).map (fermionRestrict (B.2.degree 1 l) 1) =
      (ζ⁻¹ ^ (B.2.degree 1 l / 2)) • (b₀ • U 1 l).map (fermionRestrict (B.2.degree 1 l) 1)
    rw [smul_comm, VectorMeasure.map_smul]
  have : ∀ l, IsFiniteMeasure (M l).variation := fun l => complexMeasure_isFiniteMeasure_variation _
  have hcar : HasSum (fun l : B.1 1 => c (d + 2) *
      planeLabelTerm D (B.2.degree 1) (B.2.colors 1) (B.2.directions 1) M (d + 2) l β p)
      ((markedFlow D (selectedOrdinaryUVEndpoint P i) (markedUVRaw D) g 1 0).symbol (d + 1) β p) :=
    hB1 d β p hp hcons
  have hcar' := hasSum_planeLabel_normalize D (B.2.degree 1) (B.2.colors 1) (B.2.directions 1) M c
    ζ _ d β p hcar
  refine hcar'.congr_fun fun l => ?_
  have hf : (fun l : B.1 1 => markedPush (nativePositionMarkedUntrimmedDegree B.2)
      (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ) (Sum.inl l)) =
      fun l => (ζ⁻¹ ^ (B.2.degree 1 l / 2)) • M l := funext hfam
  rw [hf]

/-- **(a) on small members, unconditionally.**  The untrimmed one-source integration step
`Packet7W4MarkedUntrimmedStep` holds below a quartic guard and a coupling radius chosen before the
chart.  This is `packet7W4_markedUntrimmedStep_small_of_wickLabelSum` with the Wick part
`Packet7W4MarkedWickLabelSum` supplied by `packet7W4MarkedWickLabelSum_of_sectorData` from the
first-shell data of the chain of that theorem together with the ordinary B1, the exact support of the
ordinary seed, the size data of the ordinary seed words, the chart-uniform exact support of the raw
marked seed, the Steiner masses of the combined seed and the history mass and hint estimates. -/
theorem packet7W4_markedUntrimmedStep_small (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
          ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          Packet7W4MarkedUntrimmedStep P i g := by
  classical
  obtain ⟨S₀, hS₀, H₀⟩ := packet7W4_markedB1_small support
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_B1_small support 1 hsupport one_pos
  obtain ⟨S₂, hS₂, H₂⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  obtain ⟨S₃, hS₃, H₃⟩ := selectedSeedWords_sizeData_small support hsupport
  refine ⟨min (min S₀ S₁) (min S₂ S₃), lt_min (lt_min hS₀ hS₁) (lt_min hS₂ hS₃), ?_⟩
  intro W s b P hs
  obtain ⟨R₀, hR₀, h₀⟩ := H₀ W s b P (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨R₁, hR₁, h₁⟩ := H₁ W s b P (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨η₂, R₂, C₂, hη₂, hR₂, hC₂, h₂⟩ :=
    H₂ W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨R₃, hR₃, h₃⟩ := H₃ W s b P (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨rS, hrS, hS⟩ := packet7W4MarkedUntrimmedSizeData_small P
  obtain ⟨c₁, cΓ, hc₁, hcΓ, HM⟩ := packet7W4_bulkOne_shellBounds_uniform P
  have hρ : 0 < 16 * Real.sqrt cΓ + 1 := by positivity
  obtain ⟨η, hη, HM'⟩ := HM (16 * Real.sqrt cΓ + 1) le_rfl
  obtain ⟨ηm, d, M, hηm, hd, hM, hJ⟩ :=
    markedUVRaw_normalize_normAt_le_uniform P hsupport (16 * Real.sqrt cΓ + 1) hρ
  obtain ⟨dI, hdI, hIraw⟩ := markedUVRaw_exactMomentumSupport_uniform P
  have hκ : 0 < min η ηm := lt_min hη hηm
  obtain ⟨ε, r, hε, hr, hreserve, HM''⟩ := HM' (min η ηm) hκ (min_le_left _ _)
  obtain ⟨r₅, hr₅, h₅⟩ := packet7W4_selectedNativeRatios_one_le_uniform P
  obtain ⟨rz, hrz, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  obtain ⟨κ₁, rW, hκ₁, hrW, hSt⟩ := packet7W4_combinedSeed_steiner_small P
  obtain ⟨κH, hκH, hHint⟩ := planeHintAtDep_of_spatialMass.{0} P
  obtain ⟨κM, hκM, hHist⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  obtain ⟨dN, hdN, hNeut⟩ := selectedMarkedUntrimmedRows_neutral_uniform P
  have hκS : 0 < min κ₁ (min κH κM) := lt_min hκ₁ (lt_min hκH hκM)
  refine ⟨ε, min r (min d (min dI (min r₅ (min rz (min R₀ (min R₁ (min R₂ (min R₃ (min rS
    (min rW dN)))))))))), hε, ?_, fun i g hg hq => ?_⟩
  · simp only [lt_min_iff]
    exact ⟨hr, hd, hdI, hr₅, hrz, hR₀, hR₁, hR₂, hR₃, hrS, hrW, hdN⟩
  simp only [lt_min_iff] at hg
  obtain ⟨hg₁, hg₂, hgI, hg₃, hgz, hg₀, hg₁', hg₂', hg₃', hgS, hgW, hgN⟩ := hg
  have hgball : g ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hg₁
  obtain ⟨x, hx, hsmall, hrat, hSh, hV⟩ := HM'' i g hgball hq (h₅ i g hg₃)
  have hz0 : ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 96 :=
    hratio i g (mem_ball_zero_iff.mpr hgz)
  have hz1' : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]; exact hz0.trans (by norm_num)
  have hδ : nativeDivisor (packet7C3SelectedChart P i) g 0 ≠ 0 := by
    have h0 := hrat 0 zero_le_one
    intro h
    have h1 : packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 = -1 := by
      have h2 : nativeDivisor (packet7C3SelectedChart P i) g 0 =
          1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 := rfl
      rw [h2] at h
      linear_combination h
    rw [h1] at h0
    simp at h0
  obtain ⟨T⟩ := hSh 0 zero_le_one
  have hres1 : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / (16 * Real.sqrt cΓ + 1)) ≤ 1 := by
    simpa using hreserve 1 (by simp)
  have hJcap := hJ 1 i (min η ηm) hκ.le (min_le_right _ _) g (mem_ball_zero_iff.mpr hg₂)
  have hsplit : Packet7W4MarkedStepSymbolSplit P i g := by
    unfold Packet7W4MarkedStepSymbolSplit
    intro D A J d' β p
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    exact markedStep_symbol_of_shellControl D (packet7C3SelectedNativeRatios D g) 0 hκ hρ T
      hres1 (bulk D (fun z => selectedOrdinaryUVEndpoint P i z) g 0)
      J hx hM hsmall (hV 0 zero_le_one) hJcap d' β p
  have hW : Packet7W4MarkedWickLabelSum P i g := by
    let D := packet7C3SelectedChart P i
    let B := Packet7W1SelectedCombinedBase D 1
    let b₀ := packet7C3ComplexOutgoingDensity D g 0 1
    let ζ := nativeDivisor D g 0
    let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
    let M' := markedPush (nativePositionMarkedUntrimmedDegree B.2)
      (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U ℓ)
    have hκS₁ : min κ₁ (min κH κM) ≤ κ₁ := min_le_left _ _
    have hκSH : min κ₁ (min κH κM) ≤ κH := (min_le_right _ _).trans (min_le_left _ _)
    have hκSM : min κ₁ (min κH κM) ≤ κM := (min_le_right _ _).trans (min_le_right _ _)
    have hUfin : ∀ m l, IsFiniteMeasure (U m l).variation :=
      fun _ _ => complexMeasure_isFiniteMeasure_variation _
    have hVexact := bulk_exactMomentumSupport_zero_of_shellBounds D
      (fun z => selectedOrdinaryUVEndpoint P i z) g hκ hρ hx hsmall (h₂ i g hg₂'.le).2.2.1
      (hrat 0 zero_le_one) hreserve ⟨T⟩ (hV 0 zero_le_one)
    have hJexact := (hIraw 1 i g (mem_ball_zero_iff.mpr hgI)).normalize ζ
    have hJneut : ((markedUVRaw D g 1).normalize ζ).ReferenceFlavorNeutral := by
      intro n a y h
      simp only [JetKernel.normalize, markedUVRaw_referenceFlavorNeutral D g 1 n a y h, mul_zero]
    have hVneut := bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g 0
    have hcarry := markedCarry_planeLeafSymbolInv P i g (h₀ i g hg₀.le)
    have hVInv := h₁ i g hg₁'.le
    have hsize0 := (h₃ i g hg₃'.le).1
    have hWinFam : ∀ (m : Fin 2) (l : B.1 m), ∫⁻ y, referencePlanar_steinerWeight
        (min κ₁ (min κH κM)) (((2 : ℝ) ^ 0)⁻¹ • y) ∂(U m l).variation < ⊤ :=
      fun m l => hSt i g hgW _ hκS hκS₁ m l
    have hmass : ∀ a : NativePositionMarkedWickIndex B.2,
        PlaneHistoryMass D g 0 a.2.val 0 (fun v => B.2.directions _ (a.1.2 v))
          (fun v => U _ (a.1.2 v)) 1 := by
      intro a
      have : ∀ v, IsFiniteMeasure (U _ (a.1.2 v)).variation :=
        fun v => complexMeasure_isFiniteMeasure_variation _
      exact hHist i g 0 hz1' _ hκS.le hκSM a.2.val 0 (fun v => B.2.directions _ (a.1.2 v))
        (fun v l => combinedBase_directions_length D _ _ l)
        (fun v => ⟨Sum.inl ⟨0, B.2.positive _ _⟩⟩) (fun v => U _ (a.1.2 v)) 1
        (fun v => hWinFam _ _)
    have hStBlk : ∀ (m : Fin 2) (l : B.1 m), ∫⁻ x, referencePlanar_steinerWeight
        (min κ₁ (min κH κM)) (((2 : ℝ) ^ 0)⁻¹ • x)
        ∂(markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l)) m l).variation < ⊤ := by
      intro m
      refine Fin.cases (motive := fun m => ∀ l : B.1 m, ∫⁻ x, referencePlanar_steinerWeight
        (min κ₁ (min κH κM)) (((2 : ℝ) ^ 0)⁻¹ • x)
        ∂(markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l)) m l).variation < ⊤)
        (fun l => hWinFam 0 l) (fun n => ?_) m
      have hn : n = 0 := Fin.eq_zero n
      subst hn
      intro l
      have heq : markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l)) 1 l =
          ((b₀ * ζ⁻¹ ^ (B.2.degree 1 l / 2)) • U 1 l).map (fermionRestrict (B.2.degree 1 l) 1) := by
        change (b₀ • ((ζ⁻¹ ^ (B.2.degree 1 l / 2)) • U 1 l)).map
          (fermionRestrict (B.2.degree 1 l) 1) = _
        rw [smul_smul]
      have key := steinerMass_map_fermionRestrict_lt_top (B.2.positive 1 l) _ hκS.le
        (((2 : ℝ) ^ 0)⁻¹) (b₀ * ζ⁻¹ ^ (B.2.degree 1 l / 2)) (U 1 l) (hWinFam 1 l)
      rw [← heq] at key
      exact key
    have hint : ∀ d r : ℕ, PlaneHintAtDep P i 0 (ι := fun v => B.1 (nativePositionTupleSector 1 v))
        (fun v => B.2.degree (nativePositionTupleSector 1 v))
        (fun v => B.2.colors (nativePositionTupleSector 1 v))
        (fun v => B.2.directions (nativePositionTupleSector 1 v))
        (fun v => markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l)) (nativePositionTupleSector 1 v))
        g d (0 : Fin (r + 1)) 1 := by
      intro d r
      have : ∀ (v : Fin (r + 1)) (l : B.1 (nativePositionTupleSector 1 v)),
          IsFiniteMeasure (markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l))
            (nativePositionTupleSector 1 v) l).variation :=
        fun _ _ => complexMeasure_isFiniteMeasure_variation _
      exact hHint i g 0 hz1' _ hκS.le hκSH (r := r)
        (ι := fun v => B.1 (nativePositionTupleSector 1 v))
        (fun v => B.2.degree (nativePositionTupleSector 1 v))
        (fun v => B.2.colors (nativePositionTupleSector 1 v))
        (fun v => B.2.directions (nativePositionTupleSector 1 v))
        (fun v => markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l)) (nativePositionTupleSector 1 v))
        (fun v l => B.2.positive _ l) (fun v l k => combinedBase_directions_length D _ l k)
        (fun v l => hStBlk _ l) d 0 1
    have hflav : ∀ (m : Fin 2) (l : B.1 m), PlaneFlavourNeutral D (B.2.colors m l) ∨
        markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l)) m l = 0 := by
      intro m
      refine Fin.cases (motive := fun m => ∀ l : B.1 m, PlaneFlavourNeutral D (B.2.colors m l) ∨
        markedPlaneBlocks B.2 U (fun l => M' (Sum.inl l)) m l = 0)
        (fun l => selectedOrdinaryUVSeedWords_planeRowsNeutral P i g 0 l) (fun n => ?_) m
      have hn : n = 0 := Fin.eq_zero n
      subst hn
      intro l
      rcases hNeut i g hgN (Sum.inl l) with h | h
      · exact Or.inl h
      · right
        change (b₀ • nativePositionMarkedUntrimmedRows B.2 D g 0 U (Sum.inl l)).map
          (fermionRestrict (B.2.degree 1 l) 1) = 0
        rw [h]
        exact smul_map_fermionRestrict_zero b₀
    have hsum : ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
        Summable (fun m : MarkIx (sourceRGIntegration D
          (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true)) 0 =>
          (markedTerm (sourceRGIntegration D
            (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true)) 0
            (bulk D (selectedOrdinaryUVEndpoint P i) g 0) ((markedUVRaw D g 1).normalize ζ) m).symbol
            (d + 1) β p) := by
      intro d β p
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      exact summable_markedTerm_symbol_of_shellControl D (packet7C3SelectedNativeRatios D g) 0 hκ hρ
        T hres1 (bulk D (selectedOrdinaryUVEndpoint P i) g 0) ((markedUVRaw D g 1).normalize ζ)
        hx hM hsmall (hV 0 zero_le_one) hJcap d β p
    exact packet7W4MarkedWickLabelSum_of_sectorData P i g hz1' hUfin T hκ hρ
      (hJcap.trans_lt ENNReal.ofReal_lt_top) ((hV 0 zero_le_one).trans_lt ENNReal.ofReal_lt_top)
      hJexact hVexact hJneut hVneut hcarry hVInv hsize0 (hS i g hgS b₀) hmass hint hflav hsum
  exact packet7W4_markedUntrimmedStep_of_wickLabelSum P i g hδ (h₀ i g hg₀.le)
    (hS i g hgS _) hsplit hW

/-- **The plane label sum of the actual first-shell rows on small members** (the planar part of
`Packet7W4MarkedConservedSumsOfB1Small`, from (a), (b) and (c), without the zero-mode bilinear).
On the strict adapted disc of radius `2 * infraredScale D.shell 0`, at conserved momenta, the plane
label terms of the fermion restrictions of the rows `b₀ • Y` of the first plane successor
(`nativePositionShellRowsP`, prescribed one-source contacts zero), weighted by the seed factor, sum
to the symbol of `markedFlow … 1 1` minus the seed factor times `b₀` times the momentum independent
constants `markedTrimLoc` removed by the marked trim. -/
theorem packet7W4_markedShellRows_labelSum_small (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x})
      (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
          ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          let D := packet7C3SelectedChart P i
          let B := Packet7W1SelectedCombinedBase D 1
          let b₀ := packet7C3ComplexOutgoingDensity D g 0 1
          let U := packet7W1SelectedCombinedPlaneSeed D g 1 (packet7W4OrdinaryZeroWords P i g)
          let rows := nativePositionMarkedUntrimmedRows B.2 D g 0 U
          let pc := Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
            (nativePositionPrescribedContacts D g 1 1 0) (fun _ _ => 0)
          let Y := nativePositionShellRowsP B.2 nativePositionLocalWordLabels D g 0 U pc
          ∀ (d : ℕ) (β : Fin (d + 2) → Fin 4) (p : Fin (d + 2) → ℝ × ℝ),
            (∀ k, momentumNorm (D.A (p k)) < 2 * infraredScale D.shell 0) →
            (∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) →
            HasSum (fun l : NativePositionShellLabel B.2 (C := NativePositionLocalLabel) 1 =>
              (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) *
                planeLabelTerm D
                  ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).degree 1)
                  ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).colors 1)
                  ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).directions 1)
                  (fun l => (b₀ • Y 1 l).map (fermionRestrict
                    ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).degree 1 l) 1))
                  (d + 2) l β p)
              ((markedFlow D (selectedOrdinaryUVEndpoint P i) (markedUVRaw D) g 1 1).symbol
                  (d + 1) β p -
                (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) * b₀ *
                  ∑' ℓ, markedTrimLoc D (nativePositionMarkedUntrimmedDegree B.2)
                    (nativePositionMarkedUntrimmedColors B.2)
                    (nativePositionMarkedUntrimmedDirections B.2)
                    rows (nativePositionMarkedUntrimmedTrim B.2) (d + 2) ℓ β) := by
  classical
  obtain ⟨Sa, hSa, Ha⟩ := packet7W4_markedUntrimmedStep_small support hsupport
  refine ⟨Sa, hSa, fun W s b P hs => ?_⟩
  obtain ⟨ε, r, hε, hr, Ha'⟩ := Ha W s b P hs
  obtain ⟨rc, hrc, Hc⟩ := packet7W4_markedTrimDefect_small P
  obtain ⟨d₀, hfloor⟩ := packet7W4_outgoingDensityFloor P
  obtain ⟨-, hd₀, h₀⟩ := hfloor
  refine ⟨ε, min r (min rc d₀), hε, lt_min hr (lt_min hrc hd₀), fun i g hg hq => ?_⟩
  simp only [lt_min_iff] at hg
  obtain ⟨hg₁, hg₂, hg₃⟩ := hg
  intro D B b₀ U rows pc Y d β p hdisc hcons
  have hA : HasSum (fun ℓ => (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) *
      planeLabelTerm D (nativePositionMarkedUntrimmedDegree B.2)
        (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
        (markedPush (nativePositionMarkedUntrimmedDegree B.2) (fun ℓ => b₀ • rows ℓ)) (d + 2) ℓ β p)
      ((markedFlow D (selectedOrdinaryUVEndpoint P i) (markedUVRaw D) g 1 1).symbol (d + 1) β p) :=
    Ha' i g hg₁ hq d β p hdisc hcons
  have hb₀ : b₀ ≠ 0 := by
    have h := h₀ i g hg₃.le
    change 1 / 2 ≤ ‖b₀‖ at h
    intro h0
    rw [h0, norm_zero] at h
    linarith
  have hc : (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hbase := packet7C3PositionScale_pos D
    have hscale : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
    unfold packet7C3SeedPhysicalFactor
    exact (mul_pos (pow_pos hbase _) (pow_pos (div_pos (Real.sqrt_pos.mpr hscale) hbase) _)).ne'
  set cc : ℂ := (packet7C3SeedPhysicalFactor D (d + 2) : ℂ) with hcc
  have hcb : cc * b₀ ≠ 0 := mul_ne_zero hc hb₀
  have hpush : markedPush (nativePositionMarkedUntrimmedDegree B.2) (fun ℓ => b₀ • rows ℓ) =
      fun ℓ => b₀ • markedPush (nativePositionMarkedUntrimmedDegree B.2) rows ℓ := by
    funext ℓ
    exact VectorMeasure.map_smul b₀
  have : ∀ ℓ, IsFiniteMeasure (markedPush (nativePositionMarkedUntrimmedDegree B.2) rows ℓ).variation :=
    fun _ => complexMeasure_isFiniteMeasure_variation _
  have hS : HasSum (fun ℓ => planeLabelTerm D (nativePositionMarkedUntrimmedDegree B.2)
        (nativePositionMarkedUntrimmedColors B.2) (nativePositionMarkedUntrimmedDirections B.2)
        (markedPush (nativePositionMarkedUntrimmedDegree B.2) rows) (d + 2) ℓ β p)
      ((cc * b₀)⁻¹ * (markedFlow D (selectedOrdinaryUVEndpoint P i) (markedUVRaw D) g 1 1).symbol
        (d + 1) β p) := by
    refine (hA.mul_left (cc * b₀)⁻¹).congr_fun fun ℓ => ?_
    rw [hpush, planeLabelTerm_smul_label (a := fun _ => b₀)]
    field_simp
  have hmom : ∀ k, momentumNorm (D.A (p k)) ≤ 2 * infraredScale D.shell 0 := fun k => (hdisc k).le
  have hT := Hc i g hg₂ (d + 2) β p hcons hmom _ hS
  have hT' := hT.mul_left (cc * b₀)
  convert hT' using 1
  · funext l
    have : ∀ l, IsFiniteMeasure ((Y 1 l).map (fermionRestrict
        ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).degree 1 l) 1)).variation :=
      fun _ => complexMeasure_isFiniteMeasure_variation _
    have hmap : (fun l => (b₀ • Y 1 l).map (fermionRestrict
        ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).degree 1 l) 1)) =
        fun l => b₀ • (Y 1 l).map (fermionRestrict
          ((nativePositionShellWordLabels B.2 nativePositionLocalWordLabels).degree 1 l) 1) := by
      funext l
      exact VectorMeasure.map_smul b₀
    rw [hmap, planeLabelTerm_smul_label (a := fun _ => b₀)]
    ring
  · field_simp
    ring

end TiltedIsing.Impl.Reference.Packet7R1
