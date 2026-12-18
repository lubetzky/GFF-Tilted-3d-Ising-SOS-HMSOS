-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySlopeLimit
public import TiltedIsing.Impl.Reference.PositionRowContactLimit
import TiltedIsing.Impl.Reference.PlanePrescribedHistoryMass
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRawKineticMesh
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySubsetEngineering
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Convergence of a raw retained kinetic contact at a prescribed ratio -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- For one retained subset of a fixed prepared tuple, every degree-two
Taylor contact has the signed auxiliary-period limit at the prescribed
incoming ratio. The outgoing divisor is one in both reads. -/
theorem selectedPositionRetainedSubset_contactAmplitude_tendsto_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
    (hz : ‖z‖ < 1/4)
    {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (keepSource : Fin 0 → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hWin : ∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(U i).variation) < ⊤)
    (lab : NativePositionLocalLabel 0) (hl : nativePositionLocalWordLabels.degree 0 lab = 2) :
    let D := packet7C3SelectedChart P i
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
        haveI : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L.1)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
            (mul_pos (packet7InitialRadius_half_pos D) L.2)⟩
        nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
          (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.1) ((2 : ℝ)^j)⁻¹
            (inv_pos.mpr (pow_pos zero_lt_two _))) K.colors 1
          (K.coefficient (selectedTorusGeometryAtRatio D z j L.1) root dirs keepSource U
            inputScale orderFactor) lab)
      (comap Subtype.val atTop)
      (𝓝 (nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.colors 1
          (K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource U
            inputScale orderFactor) lab)) := by
  intro D
  let ι := {L : ℝ // 0 < L}
  let l : Filter ι := comap Subtype.val atTop
  let σ := packet7InitialRadius D / 2
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let Tf : ι → ℝ := fun L => σ * L.1
  have hT : ∀ L : ι, Fact (0 < Tf L) := fun L => ⟨mul_pos hσ L.2⟩
  have hrT : ∀ L : ι, Fact (0 < R * Tf L) := fun L => ⟨mul_pos hR (mul_pos hσ L.2)⟩
  have hWin0 (k : Fin (r+1)) :
      (∫⁻ y, referencePlanar_steinerWeight 0 (R • y) ∂(U k).variation) < ⊤ := by
    have := hSlots k
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_zero_le hκ (R • y)).trans_lt
      (hWin k)
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin 0 := .inl ⟨0, K.degree_pos⟩
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
  let rowT (L : ι) (H : Hist) := nativePositionPlacedHistoryRow
    (selectedTorusGeometryAtRatio D z j L.1) A K.pick H root χ ψ dirs keepSource anchor U factor
  let rowP (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let WT (L : ι) := @ite _ (∀ H : Hist, IsFiniteMeasure (rowT L H).variation)
    (Classical.propDecidable _) (∑ H, rowT L H) 0
  let WP := K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource U inputScale
    orderFactor
  have hWP : WP = ∑ H : Hist, rowP H := rfl
  -- finiteness
  have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    simp only [nativeStepRatio, gmt20NativePotential_zero_coupling, scalarRatio_zero_potential]
    norm_num
  obtain ⟨κp, hκp, hPl⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient P
  have hPfin (H : Hist) : IsFiniteMeasure (rowP H).variation := by
    have hM : (∫⁻ y, referencePlanar_steinerWeight 0 (R • y) ∂(rowP H).variation) < ⊤ :=
      (hPl i 0 j z hFree hz.le 0 le_rfl hκp.le A K.pick rfl rfl H root χ ψ dirs hDirs hSlots
        keepSource anchor U factor hWin0).2.2
    let : Nonempty (Fin K.degree ⊕ Fin 0) := ⟨anchor⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le 0 le_rfl (R • x)).trans_lt hM
  have : IsFiniteMeasure WP.variation := by
    have : IsFiniteMeasure (∑ H : Hist, (rowP H).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr (fun H _ => (hPfin H).measure_univ_lt_top)
    rw [hWP]
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ rowP)
  have hSlope (H : Hist) (k₀ k₁ : Fin K.degree ⊕ Fin 0) (axis : Fin 2) :=
    selectedPositionPlacedHistory_affineTest_tendsto_atRatio P i z j hz A K.pick rfl rfl H
      root χ ψ dirs hDirs hSlots keepSource anchor k₀ k₁ axis 0 1 U factor hWin0
  simp only [zero_add, one_mul] at hSlope
  have hTfin : ∀ᶠ L in l, ∀ H : Hist, IsFiniteMeasure (rowT L H).variation := by
    rw [eventually_all]
    intro H
    exact (hSlope H anchor anchor 0).2.1
  have hWT (L : ι) (hL : ∀ H : Hist, IsFiniteMeasure (rowT L H).variation) :
      WT L = ∑ H, rowT L H := ite_eq_left hL
  let (L : ι) : IsFiniteMeasure (WT L).variation := by
    by_cases hL : ∀ H : Hist, IsFiniteMeasure (rowT L H).variation
    · rw [hWT L hL]
      let (H : Hist) : IsFiniteMeasure (rowT L H).variation := hL H
      exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
    · have h0 : WT L = 0 := ite_eq_right hL
      rw [h0, VectorMeasure.variation_zero]
      infer_instance
  refine (tendsto_nativePositionContactAmplitude_of_tests (l := l) Tf R hR
    (K.trim dirs (nativePositionSourceDegree_le 0)) K.colors WT WP lab hl ?_ ?_).congr' ?_
  · intro i₀
    let sgn (L : ι) : ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) → ℂ :=
      (referenceUV_positiveWrap (Tf L) (.inl i₀)).piecewise (fun _ => (1 : ℂ)) (fun _ => -1)
    have hsgn (L : ι) : Measurable (sgn L) ∧ ∀ z, ‖sgn L z‖ ≤ 1 := by
      refine ⟨Measurable.piecewise (referenceUV_positiveWrap_measurable (Tf L) (.inl i₀))
        measurable_const measurable_const, fun z => ?_⟩
      by_cases hz : z ∈ referenceUV_positiveWrap (Tf L) (.inl i₀)
      · simp [sgn, Set.piecewise_eq_of_mem _ _ _ hz]
      · simp [sgn, Set.piecewise_eq_of_notMem _ _ _ hz]
    have hsum : Tendsto (fun L => ∑ H : Hist, ∫ᵛ x, sgn L x
        ∂[ContinuousLinearMap.mul ℝ ℂ; rowT L H]) l
        (𝓝 (∑ H : Hist, ∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; rowP H])) :=
      tendsto_finsetSum _ fun H _ =>
        by
          have h := (selectedPositionPlacedHistory_affineTest_tendsto_atRatio P i z j hz A K.pick
            rfl rfl H root χ ψ dirs hDirs hSlots keepSource anchor (.inl i₀) (.inl i₀) 0
              1 0 U factor hWin0).2.2
          have hn : (-(fun _ : (Fin K.degree ⊕ Fin 0) → ℝ × ℝ => (1 : ℂ))) =
              (fun _ => (-1 : ℂ)) := rfl
          simpa only [zero_mul, add_zero, Function.comp_def, hn, sgn, rowT, rowP] using h
    have hP : (∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; WP]) =
        ∑ H : Hist, ∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; rowP H] := by
      rw [hWP]
      exact VectorMeasure.integral_finsetSum_vectorMeasure fun H _ =>
        haveI := hPfin H; integrable_const (1 : ℂ)
    rw [hP]
    refine hsum.congr' ?_
    filter_upwards [hTfin] with L hL
    change _ = ∫ᵛ x, sgn L x ∂[ContinuousLinearMap.mul ℝ ℂ; WT L]
    rw [hWT L hL]
    refine (VectorMeasure.integral_finsetSum_vectorMeasure fun H _ => ?_).symm
    have := hL H
    exact (integrable_const (1 : ℝ)).mono' (hsgn L).1.aestronglyMeasurable
      (ae_of_all _ (hsgn L).2)
  · intro i₀ i₁ axis
    let slope (L : ι) : ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) → ℂ :=
      let gL : ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) → ℂ := fun x =>
        (nativePositionQuadraticComponent (referenceUV_wrapReanchor (Tf L) (.inl i₀) x (.inl i₁))
          axis : ℂ)
      (referenceUV_positiveWrap (Tf L) (.inl i₀)).piecewise
        (gL ∘ referenceUV_wrapReanchor (Tf L) (.inl i₀))
        (-(gL ∘ referenceUV_wrapReanchor (Tf L) (.inl i₀)))
    let T₀ : ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) → ℂ := fun x =>
      (nativePositionQuadraticComponent (x (.inl i₁) - x (.inl i₀)) axis : ℂ)
    have hPi (H : Hist) : (rowP H).Integrable T₀ := (hSlope H (.inl i₀) (.inl i₁) axis).1
    refine ⟨?_, ?_⟩
    · rw [hWP]
      exact VectorMeasure.Integrable.finsetSum_vectorMeasure fun H _ => hPi H
    have hsum : Tendsto (fun L => ∑ H : Hist, ∫ᵛ x, slope L x
        ∂[ContinuousLinearMap.mul ℝ ℂ; rowT L H]) l
        (𝓝 (∑ H : Hist, ∫ᵛ x, T₀ x ∂[ContinuousLinearMap.mul ℝ ℂ; rowP H])) :=
      tendsto_finsetSum _ fun H _ => (hSlope H (.inl i₀) (.inl i₁) axis).2.2
    have hP : (∫ᵛ x, T₀ x ∂[ContinuousLinearMap.mul ℝ ℂ; WP]) =
        ∑ H : Hist, ∫ᵛ x, T₀ x ∂[ContinuousLinearMap.mul ℝ ℂ; rowP H] := by
      rw [hWP]
      exact VectorMeasure.integral_finsetSum_vectorMeasure fun H _ => hPi H
    change Tendsto _ l (𝓝 (∫ᵛ x, T₀ x ∂[ContinuousLinearMap.mul ℝ ℂ; WP]))
    rw [hP]
    refine hsum.congr' ?_
    filter_upwards [hTfin] with L hL
    change _ = ∫ᵛ x, slope L x ∂[ContinuousLinearMap.mul ℝ ℂ; WT L]
    rw [hWT L hL]
    refine (VectorMeasure.integral_finsetSum_vectorMeasure fun H _ => ?_).symm
    have := hL H
    obtain ⟨hm, hb⟩ := slopeTest_measurable_and_le (Tf L) (.inl i₀ : Fin K.degree ⊕ Fin 0)
      (.inl i₁) axis
    exact (integrable_const (Tf L / 2)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)

  · filter_upwards [hTfin] with L hL
    rw [hWT L hL]
    rfl

/-- The undivided raw kinetic test tends to the planar kinetic contact
once the raw rows have a common pretrim Steiner mass cap. The estimate
uses the derivative labels of the Taylor branches to make their
four-mode test vanish in the auxiliary-period limit. -/
theorem selectedPositionRetainedSubset_kineticTest_tendsto_of_pretrimMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
    (hz : ‖z‖ < 1/4) {r : ℕ} {f src : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ) (κ : ℝ) (hκ : 0 < κ)
    (hWin : ∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
      ∂(U i).variation) < ⊤) (M : ℝ≥0∞) (hM : M ≠ ⊤) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let R := ((2 : ℝ)^j)⁻¹
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let Side := {L : ℝ // 0 < L}
    let T (L : Side) := c/2 * L.val
    let hT (L : Side) : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let l : Filter Side := comap Subtype.val atTop
    let row (L : Side) :=
      letI := hT L
      K.coefficient (selectedTorusGeometryAtRatio D z j L.val)
        root dirs (Fin.elim0 : Fin 0 → Σ k, Fin (src k)) U (fun _ => 1) factor
    let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z)
      root dirs (Fin.elim0 : Fin 0 → Σ k, Fin (src k)) U (fun _ => 1) factor
    let trim := K.trim dirs (nativePositionSourceDegree_le 0)
    (∀ᶠ L in l,
      letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L).out⟩
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(row L).variation) ≤ M) →
    Tendsto (fun L : Side =>
      letI := hT L
      nativeKineticTestTwo c L.val
        (nativeSuccessorPairedJetWord c L.val (T L) a K.colors (K.directions dirs) (row L))) l
      (𝓝 ((Q.sqrtDisc : ℂ) * (Complex.I * nativePositionContactAmplitude trim
        nativePositionTrimGeometryP K.colors 1 plane (nativePositionKineticLabel true 1)))) := by
  intro D c Q R a Side T hT hR l row plane trim hMass
  let test (L : Side) :=
    letI := hT L
    nativeKineticTestTwo c L.val
      (nativeSuccessorPairedJetWord c L.val (T L) a K.colors (K.directions dirs) (row L))
  let contact (L : Side) :=
    letI := hT L
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L).out⟩
    nativePositionContactAmplitude trim (nativePositionTrimGeometryT (T L) R hR) K.colors 1
      (row L) (nativePositionKineticLabel true 1)
  let contactP := nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors 1 plane
    (nativePositionKineticLabel true 1)
  have hLimit : Tendsto contact l (𝓝 contactP) :=
    selectedPositionRetainedSubset_contactAmplitude_tendsto_atRatio P i z j hz K root dirs hDirs
      hSlots Fin.elim0 U (fun _ => 1) factor hκ.le hWin _ rfl
  let C : ℝ≥0∞ := 8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let E : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (R/2))^K.degree *
    (R/2)^(ordinaryJetOrder (K.directions dirs)) / (R/2)^2)
  have hC : C ≠ ⊤ := by dsimp [C]; finiteness
  have hE : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hPeriod : Tendsto T l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  have hSize : ∀ᶠ L in l, (2 * Real.pi / c) * 2^j ≤ L.val := tendsto_comap.eventually_ge_atTop _
  have hFine : ∀ᶠ L in l, Real.pi / T L ≤ R / 2 / 2 := by
    filter_upwards [hPeriod.eventually_ge_atTop (Real.pi / (R/2/2))] with L hL
    exact (div_le_iff₀ (hT L).out).2 (by
      have h := (div_le_iff₀ (half_pos (half_pos hR))).1 hL
      simpa only [mul_comm] using h)
  have hErr : Tendsto (fun L => test L - (Q.sqrtDisc : ℂ) * (Complex.I * contact L)) l (𝓝 0) := by
    apply tendsto_zero_of_enorm_le_inversePeriod hPeriod Q.sqrtDisc R 1 hR
      one_pos C E M hC hE hM (fun _ => M) (Eventually.of_forall fun _ => le_rfl)
    filter_upwards [hSize, hFine, hMass] with L hL hFineL hMassL
    let := hT L
    let : Fact (0 < R*T L) := ⟨mul_pos hR (hT L).out⟩
    let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) (hT L).out⟩
    have hW := hMassL.trans_lt (lt_top_iff_ne_top.mpr hM)
    let : Nonempty (Fin K.degree ⊕ Fin 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
    let : IsFiniteMeasure (row L).variation := ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le
        (R*T L) κ hκ.le (R • y)).trans_lt hW⟩
    have hModes (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
        ∃ hn : n ∈ irModes c L.val,
          irEquiv c L.val (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L.val j := by
      obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
        (packet7Radius_pos D) L.property j hL n (by simpa only [Finset.insert_comm] using hn)
      exact ⟨hn', h 1⟩
    have h := trim.kinetic_sub_contact_enorm_le D L.property j R κ hR hκ hFineL hModes
      K.degree_pos K.colors (row L) hW
    have hRaw : nativeJetMass (T L) κ 1 (R/2) R (K.directions dirs) (row L) ≤ E * M := by
      unfold nativeJetMass
      simp only [one_pow, one_mul, add_zero, E]
      exact mul_le_mul' le_rfl hMassL
    refine h.trans ((mul_le_mul' le_rfl hRaw).trans_eq ?_)
    simp only [one_pow, mul_one, mul_assoc, Q, T, C, c]
  have h := hErr.add ((hLimit.const_mul Complex.I).const_mul (Q.sqrtDisc : ℂ))
  simpa only [sub_add_cancel, zero_add] using h

/-- A fixed tuple of prepared words with finite weighted plane mass
gives one pretrim mass cap for its raw retained row on all large auxiliary
periods. The period in the covariance and pin varies with the incoming
ratio kept fixed. -/
theorem selectedAuxiliaryRetainedSubset_pretrimMass_of_planeInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
      ‖z‖ ≤ 1/2 → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i a, (dirs i a).length ≤ 2) →
      ∀ (U : ∀ i, VM (f i) (src i)) [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        (∀ i, 0 < f i) →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ L : {L : ℝ // 0 < L} in comap Subtype.val atTop,
          let T := packet7InitialRadius D / 2 * L.val
          letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
          letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
          let row := K.coefficient (selectedTorusGeometryAtRatio D z j L.val) root dirs
            (Fin.elim0 : Fin 0 → Σ k, Fin (src k)) U (fun _ => 1) factor
          (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂row.variation) ≤ M := by
  classical
  obtain ⟨B, Γ, κ₀, _, _, hκ₀, H⟩ := selectedAuxiliarySubset_engineeringMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i z j hz κ hκ hcap r f src β K root dirs hDirs U _ factor D R hf hWin
  have hR : 0 < R := by dsimp [R]; positivity
  let w := ENNReal.ofReal ((Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  have hw : w ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hwfin : w ≠ ⊤ := ENNReal.ofReal_ne_top
  let C := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
    ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
    ((Nat.card (JetKernelOneStepAssignedWickTrees (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
      ENNReal.ofReal (B^r * Γ^(K.pairs-r)))
  let M (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
  have hC : C ≠ ⊤ := by dsimp [C]; finiteness
  refine ⟨w⁻¹ * ((∏ k, M k) * C), ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hw)
    (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun k _ => (hWin k).ne) hC), ?_⟩
  have hPeriod : Tendsto (fun L : {L : ℝ // 0 < L} => R * L.val) (comap Subtype.val atTop) atTop :=
    (tendsto_const_mul_atTop_of_pos hR).2 tendsto_comap
  filter_upwards [hPeriod.eventually_ge_atTop 1] with L hL
  let T := packet7InitialRadius D / 2 * L.val
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let M' (k : Fin (r+1)) := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • y i) ∂(U k).variation
  have hInput (k : Fin (r+1)) : M' k ≤ M k := by
    let : Nonempty (Slots (f k) (src k)) := ⟨.inl ⟨0,hf k⟩⟩
    exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ (R • y)
  let row := K.coefficient (selectedTorusGeometryAtRatio D z j L.val)
    root dirs (Fin.elim0 : Fin 0 → Σ k, Fin (src k)) U (fun _ => 1) factor
  let mass := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • y i) ∂row.variation
  have h := (H i z κ j L.val L.property hκ hcap hz hL K root dirs hDirs Fin.elim0 U factor 1
    zero_le_one hf (fun k => (hInput k).trans_lt (hWin k))).2
  have hBound : w * mass ≤ (∏ k, M' k) * C := by
    simpa only [one_mul, one_pow, C, w, mass, row, M', T, R, D, Pi.smul_apply] using h
  change mass ≤ _
  calc
    mass = w⁻¹ * (w * mass) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hw hwfin, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl (hBound.trans
      (mul_le_mul' (Finset.prod_le_prod' fun k _ => hInput k) le_rfl))

end TiltedIsing.Impl.Reference.Packet7R1
