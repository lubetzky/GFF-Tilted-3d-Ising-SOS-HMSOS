-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionHistorySlopeLimit
public import TiltedIsing.Impl.Reference.PositionKineticRowRead
public import TiltedIsing.Impl.Reference.PositionTorusSubsetMass
public import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Period limit of the raw contact amplitude of one undivided row

For one retained subset of an ordinary tuple, the torus coefficient is the
finite sum over the Wick histories of the placed history rows. Summing the
per-history limits of the coincident and slope tests
(`selectedPositionPlacedHistory_signTest_tendsto`,
`selectedPositionPlacedHistory_slopeTest_tendsto`) gives, through
`tendsto_nativePositionContactAmplitude_of_tests`, the period limit of every
contact amplitude of degree two, in particular of the raw kinetic contact of
each undivided ordinary row. The black and white occurrence identities of the
retained subset hold by definition. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The planar Steiner weight is nondecreasing in `κ ≥ 0`; in particular the
weight at `κ = 0` is at most the weight at any `κ ≥ 0`. -/
theorem referencePlanar_steinerWeight_zero_le {I : Type*} [Fintype I] [Nonempty I]
    {κ : ℝ} (hκ : 0 ≤ κ) (y : I → ℝ × ℝ) :
    referencePlanar_steinerWeight 0 y ≤ referencePlanar_steinerWeight κ y := by
  classical
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  have hne : (Finset.univ.image y).Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  have hl := referenceUV_steinerLength_nonneg _ hne
  gcongr

/-- A real-indexed repackaging of a limit along the positive periods. -/
theorem tendsto_dite_pos_of_subtype {F : {L : ℝ // 0 < L} → ℂ} {a : ℂ}
    (h : Tendsto F (comap Subtype.val atTop) (𝓝 a)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then F ⟨L, hL⟩ else 0) atTop (𝓝 a) := by
  have hmap : map (Subtype.val : {L : ℝ // 0 < L} → ℝ)
      (comap (Subtype.val : {L : ℝ // 0 < L} → ℝ) atTop) = atTop := by
    rw [Filter.map_comap, Subtype.range_coe_subtype, inf_eq_left, le_principal_iff]
    exact Ioi_mem_atTop 0
  rw [← hmap, tendsto_map'_iff]
  refine h.congr fun L => ?_
  simp [L.2]

open scoped Classical in
/-- The torus slope test is measurable and bounded by half the period. -/
theorem slopeTest_measurable_and_le (T : ℝ) [Fact (0 < T)] {f q : ℕ}
    (k₀ k₁ : Fin f ⊕ Fin q) (axis : Fin 2) :
    let g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ := fun x =>
      (nativePositionQuadraticComponent (referenceUV_wrapReanchor T k₀ x k₁) axis : ℂ)
    let test := (referenceUV_positiveWrap T k₀).piecewise (g ∘ referenceUV_wrapReanchor T k₀)
        (-(g ∘ referenceUV_wrapReanchor T k₀))
    Measurable test ∧ ∀ z, ‖test z‖ ≤ T/2 := by
  intro g test
  have hd : Measurable fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => referenceUV_wrapReanchor T k₀ x k₁ :=
    (measurable_pi_apply k₁).comp (referenceUV_wrapReanchor_measurable T k₀)
  have hg : Measurable g := by
    change Measurable fun x => (nativePositionQuadraticComponent
      (referenceUV_wrapReanchor T k₀ x k₁) axis : ℂ)
    unfold nativePositionQuadraticComponent
    fin_cases axis
    · exact Complex.measurable_ofReal.comp (measurable_fst.comp hd)
    · exact Complex.measurable_ofReal.comp (measurable_snd.comp hd)
  have h1 := hg.comp (referenceUV_wrapReanchor_measurable T k₀)
  refine ⟨Measurable.piecewise (referenceUV_positiveWrap_measurable T k₀) h1 h1.neg, fun z => ?_⟩
  refine (norm_slopeTest_le T k₀ k₁ axis z).trans ?_
  have hm := referenceUV_squareCellLift_mem_closedBall T
    (referenceUV_relativeTorusPositions T k₀ z k₁)
  rw [mem_closedBall_zero_iff] at hm
  exact hm

open scoped Classical in
/-- **Period limit of a degree-two contact amplitude of one retained subset.**
For a retained subset of ordinary words (no retained source), with directions
of order at most two, nonempty incoming slots and finite planar Steiner masses
of the incoming blocks at some `κ ≥ 0`, the contact amplitude of every local
label of degree two of the torus coefficient at period `L` converges, as
`L → ∞`, to the contact amplitude of the plane coefficient. -/
theorem selectedPositionRetainedSubset_contactAmplitude_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (hEven : ∀ i, Even (f i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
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
          (K.coefficient (nativePositionShellGeometryT D g j L.1) root dirs keepSource U
            inputScale orderFactor) lab)
      (comap Subtype.val atTop)
      (𝓝 (nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.colors 1
          (K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U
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
    (nativePositionShellGeometryT D g j L.1) A K.pick H root χ ψ dirs keepSource anchor U factor
  let rowP (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let WT (L : ι) := K.coefficient (nativePositionShellGeometryT D g j L.1) root dirs keepSource
    U inputScale orderFactor
  let WP := K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale
    orderFactor
  have hWT (L : ι) : WT L = ∑ H : Hist, rowT L H := rfl
  have hWP : WP = ∑ H : Hist, rowP H := rfl
  -- finiteness
  obtain ⟨Bp, κp, -, hκp, hPl⟩ := selectedPositionPlanePlacedHistory_weightedCoefficient P
  have hPfin (H : Hist) : IsFiniteMeasure (rowP H).variation :=
    (hPl i g j hz 0 le_rfl hκp.le A K.pick rfl rfl H root χ ψ dirs hDirs hSlots keepSource
      anchor U factor hWin0).1
  have : IsFiniteMeasure WP.variation := by
    have : IsFiniteMeasure (∑ H : Hist, (rowP H).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr (fun H _ => (hPfin H).measure_univ_lt_top)
    rw [hWP]
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ rowP)
  obtain ⟨Bt, κt, -, hκt, hTor⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  have hWTfin : ∀ L : ι, IsFiniteMeasure (WT L).variation := fun L =>
    (((hTor i g j hz L.2 0 le_rfl hκt.le K root dirs hDirs hEven keepSource inputScale
      orderFactor).1 U).1)
  -- the per-history tests
  have hSlope (H : Hist) (k₀ k₁ : Fin K.degree ⊕ Fin 0) (axis : Fin 2) :=
    selectedPositionPlacedHistory_slopeTest_tendsto P i g j hz A K.pick rfl rfl H root χ ψ dirs
      hDirs hSlots keepSource anchor k₀ k₁ axis U factor hWin0
  have hTfin : ∀ᶠ L in l, ∀ H : Hist, IsFiniteMeasure (rowT L H).variation := by
    rw [eventually_all]
    intro H
    exact (hSlope H anchor anchor 0).2.1
  refine tendsto_nativePositionContactAmplitude_of_tests (l := l) Tf R hR
    (K.trim dirs (nativePositionSourceDegree_le 0)) K.colors WT WP lab hl ?_ ?_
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
        selectedPositionPlacedHistory_signTest_tendsto P i g j hz A K.pick rfl rfl H root χ ψ dirs
          hDirs keepSource anchor (.inl i₀) U factor
    have hP : (∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; WP]) =
        ∑ H : Hist, ∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; rowP H] := by
      rw [hWP]
      exact VectorMeasure.integral_finsetSum_vectorMeasure fun H _ =>
        haveI := hPfin H; integrable_const (1 : ℂ)
    rw [hP]
    refine hsum.congr' ?_
    filter_upwards [hTfin] with L hL
    change _ = ∫ᵛ x, sgn L x ∂[ContinuousLinearMap.mul ℝ ℂ; WT L]
    rw [hWT L]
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
    rw [hWT L]
    refine (VectorMeasure.integral_finsetSum_vectorMeasure fun H _ => ?_).symm
    have := hL H
    obtain ⟨hm, hb⟩ := slopeTest_measurable_and_le (Tf L) (.inl i₀ : Fin K.degree ⊕ Fin 0)
      (.inl i₁) axis
    exact (integrable_const (Tf L / 2)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)

section UndividedRowsP

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k})

/-- The plane analogue of `nativePositionUndividedTupleRow`: the same retained
subset, unit input conversions, root `0`, no marked slot, with the plane
covariance and the full plane of translations. -/
@[expose] noncomputable def nativePositionUndividedTupleRowP :=
  (nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k).coefficient (nativePositionShellGeometryP D g j)
    0 (fun l => labels.directions _ (p l)) (Fin.elim0 : Fin 0 → Σ l : Fin (r+1),
      Fin (nativePositionTupleSector 0 l).val) (fun l => U _ (p l)) (fun _ => 1) 1

/-- The plane analogue of `nativePositionUndividedRowKineticContact`. -/
@[expose] noncomputable def nativePositionUndividedRowKineticContactP : ℂ :=
  let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
    (fun l => labels.colors _ (p l)) k
  nativePositionContactAmplitude (K.trim (fun l => labels.directions _ (p l))
      (nativePositionSourceDegree_le 0))
    nativePositionTrimGeometryP K.colors 1 (nativePositionUndividedTupleRowP labels D g j U p k)
    (nativePositionKineticLabel true 1)

end UndividedRowsP

/-- **Period limit of the raw kinetic contact of one undivided ordinary row.**
For words with directions of order at most two, nonempty slots, finite
variations and finite planar Steiner masses at some `κ ≥ 0`, the raw kinetic
contact of each undivided ordinary tuple row on the torus of period `L`
converges, as `L → ∞` through the positive periods, to the plane contact. -/
theorem selectedPositionUndividedRow_kineticContact_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (hSlots : ∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val))
    (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
    {κ : ℝ} (hκ : 0 ≤ κ) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (hWin : ∀ l : Fin (r+1),
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(U _ (p l)).variation) < ⊤)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :
    let D := packet7C3SelectedChart P i
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
        haveI : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L.1)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
            (mul_pos (packet7InitialRadius_half_pos D) L.2)⟩
        nativePositionUndividedRowKineticContact labels D g j L.1 U p k)
      (comap Subtype.val atTop)
      (𝓝 (nativePositionUndividedRowKineticContactP labels D g j U p k)) := by
  intro D
  exact selectedPositionRetainedSubset_contactAmplitude_tendsto P i g j hz
    (nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k) 0 (fun l => labels.directions _ (p l))
    (fun l a => hDirs _ _ a) (fun l => labels.even _ (p l)) (fun l => hSlots _ (p l))
    (Fin.elim0 : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val)
    (fun l => U _ (p l)) (fun _ => 1) 1 hκ hWin
    (nativePositionKineticLabel true 1) rfl

/-- A finite mass of every incoming word of sector `0` gives a finite mass of
every slot of an ordinary tuple. -/
theorem nativePositionTuple_wordMass_lt_top {I : Fin 2 → Type*} (F : ∀ n, I n → ℝ≥0∞)
    (h : ∀ l : I 0, F 0 l < ⊤) {r : ℕ} (p : NativePositionShellTuple I 0 r) (l : Fin (r+1)) :
    F _ (p l) < ⊤ := by
  induction l using Fin.cases with
  | zero => exact h _
  | succ l => exact h _

/-- **Period limit of the raw kinetic contact series.** On the selected chart,
for words with directions of order at most two, nonempty slots and finite
variations, whose plane prices `eP` (at some `0 < κ ≤ κ₀`) have finite sum
with `θ ∑ eP ≤ 1/2`, the averaged raw kinetic contact series `κ_L` of the
undivided ordinary rows converges, as `L → ∞` through the positive periods, to
the same series of the plane rows (dominated convergence for series with the
period-independent envelope of
`selectedPositionUndividedRows_kineticContact_planeEnvelope`, termwise limits
by `selectedPositionUndividedRow_kineticContact_tendsto`). -/
theorem selectedPositionUndividedRows_kineticContact_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val)) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let eP (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 l).variation
      (∑' l, eP l) ≠ ⊤ → ENNReal.ofReal θ * (∑' l, eP l) ≤ 1/2 →
      Tendsto (fun L : {L : ℝ // 0 < L} =>
          haveI : Fact (0 < packet7InitialRadius D / 2 * L.1) :=
            ⟨mul_pos (packet7InitialRadius_half_pos D) L.2⟩
          haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.1)) :=
            ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
              (mul_pos (packet7InitialRadius_half_pos D) L.2)⟩
          ∑' x : Σ r, NativePositionShellTuple I 0 r, ((x.1+1 : ℕ) : ℂ)⁻¹ *
            ∑ k, nativePositionUndividedRowKineticContact labels D g j L.1 U x.2 k)
        (comap Subtype.val atTop)
        (𝓝 (∑' x : Σ r, NativePositionShellTuple I 0 r, ((x.1+1 : ℕ) : ℂ)⁻¹ *
          ∑ k, nativePositionUndividedRowKineticContactP labels D g j U x.2 k)) := by
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, Henv⟩ :=
    selectedPositionUndividedRows_kineticContact_planeEnvelope P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs hSlots U _ a A ha hA h1 h2 h3 eP hfin hsmall
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hσ := packet7InitialRadius_half_pos D
  let eP' (n : Fin 2) (l : I n) :=
    ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
      R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation
  let env (x : Σ r, NativePositionShellTuple I 0 r) : ℝ≥0∞ :=
    if x.1 = 0 then ENNReal.ofReal N * (ENNReal.ofReal (R^2) * eP' _ (x.2 0))
    else ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ x.1 * ∏ l, eP' _ (x.2 l)
  have H : (∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
          [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
          [Fact (0 < (R/2) * ((packet7InitialRadius D / 2) * L))]
          (x : Σ r, NativePositionShellTuple I 0 r),
          ‖((x.1+1 : ℕ) : ℂ)⁻¹ * ∑ k, nativePositionUndividedRowKineticContact labels D g j L U x.2 k‖ₑ ≤
            (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * env x) ∧
      (ENNReal.ofReal θ * (∑' l, eP' 0 l) ≤ 1/2 →
        (∑' x, env x) ≤ ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, eP' 0 l) +
          8 * ENNReal.ofReal θ * (∑' l, eP' 0 l) * (∑' l, eP' 0 l))) :=
    Henv i g j hz κ hκ hcap labels hDirs hSlots U a A ha hA h1 h2 h3
  obtain ⟨hbd, hsum⟩ := H
  have hS : (∑' l, eP' 0 l) ≠ ⊤ := hfin
  have henv : (∑' x, (72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * env x) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ?_ (hsum hsmall))
    finiteness
  -- each tuple word has a finite plane mass
  have hWin0 (l : I 0) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 l).variation) < ⊤ := by
    have hl : eP' 0 l ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hS l
    have hc : ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
        R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    refine lt_top_iff_ne_top.mpr fun htop => hl ?_
    change _ * _ = ⊤
    rw [htop, ENNReal.mul_top hc]
  refine tendsto_tsum_of_enorm_le_envelope _ _ _ henv (Eventually.of_forall fun L x => ?_)
    fun x => ?_
  · have : Fact (0 < (R/2) * (packet7InitialRadius D / 2 * L.1)) :=
      ⟨mul_pos (half_pos hR) (mul_pos hσ L.2)⟩
    exact @hbd L.1 L.2 ⟨mul_pos hσ L.2⟩ ⟨mul_pos hR (mul_pos hσ L.2)⟩ this x
  · obtain ⟨r, p⟩ := x
    refine (tendsto_finsetSum _ fun k _ => ?_).const_mul _
    exact selectedPositionUndividedRow_kineticContact_tendsto P i g j hz labels hDirs hSlots U
      hκ.le p (nativePositionTuple_wordMass_lt_top
        (fun n l => ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation)
        hWin0 p) k

end TiltedIsing.Impl.Reference.Packet7R1
