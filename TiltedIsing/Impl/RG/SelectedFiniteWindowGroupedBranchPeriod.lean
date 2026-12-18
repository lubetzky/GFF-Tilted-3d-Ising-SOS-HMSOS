-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNormalizedTrimLimit
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingCut
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # Large-period variation of the allocated grouped Taylor branches -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1
open PlaneContract

/-- Each signed Taylor branch on a moving grouped word table has the
corresponding plane limit. The same ordered allocation, retained cut,
branch and outgoing field division are used on both sides. -/
theorem finiteWindowGroupedTrimBranch_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ κ' : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ →
      ∀ (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
      {r m : ℕ} (hm : m ≤ 2) (p : FiniteWindowGroupedCutIndex r) (col : Fin m → Fin 3)
      (alloc : Fin m → Fin (r+1)) (cap : ℝ≥0∞), cap ≠ ⊤ →
      ∀ (z : ℝ → ℂ) (z₀ : ℂ), ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let K := finiteWindowGroupedCut p.1 p.2
      let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
      let keep := finiteWindowAllocationSlots alloc
      let word (Y : SelectedPlaneWords) (k : Fin (r+1)) :=
        Y (p.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.1 k).2
          (fun l => col (keep.symm ⟨k,l⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        let : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let trim := nativePositionTrimOfPositiveAtMostTwo (K.directions dirs)
        K.degree_even K.degree_pos hm
      let torus (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        K.coefficient (selectedTorusGeometryAtRatio D (z L.val) j L.val)
          0 dirs keep (word (U L)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
      let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z₀)
        0 dirs keep (word V) (fun _ => 1) ((r+1 : ℂ)⁻¹)
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      (∀ L k, IsFiniteMeasure (word (U L) k).variation) →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V k).variation) < ⊤) →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(word V k).variation) < ⊤) →
      (∀ᶠ L in l, ∀ k, mass L (word (U L) k) ≤ cap ∧ mass L (word V k) ≤ cap) →
      (∀ k, Tendsto (fun L => mass L (word (U L) k - word V k)) l (𝓝 0)) →
      ∀ (a : Side → ℂ) (a₀ : ℂ), 1 + a₀ ≠ 0 → Tendsto a l (𝓝 a₀) →
      ∀ b : trim.Branch,
        Tendsto (fun L =>
          letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
          letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          let A := trim.measure (nativePositionTrimGeometryT (T L).val R hR) (torus L) b
          let B := trim.measure nativePositionTrimGeometryP plane b
          ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
            ∂(((1 + a L)⁻¹ ^ (K.degree/2)) • A -
              ((1 + a₀)⁻¹ ^ (K.degree/2)) • B).variation) l (𝓝 0) := by
  obtain ⟨κ₁,hκ₁,hVar⟩ := selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  obtain ⟨κ₂,hκ₂,hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j κ κ' hκ hReserve hκcap U V r m hm p col alloc cap hcap z z₀ hz hzLim
    D Side l T R hR K dirs keep word mass trim torus plane hg hU hV hVStrong hBounds hDiff a a₀ ha₀ ha b
  have hPos (k : Fin (r+1)) := (p.1 k).1.property.2
  have hd (k : Fin (r+1)) (a : Fin (p.1 k).1.val) : (dirs k a).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hSlots (k : Fin (r+1)) : Nonempty (Slots (p.1 k).1.val (finiteWindowAllocationDegree alloc k)) :=
    ⟨.inl ⟨0,hPos k⟩⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (word V k).variation := ⟨by
    letI := hSlots k
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt
      (hV k)⟩
  have hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂plane.variation) < ⊤ :=
    hPlane i g j z₀ hg hz.le κ' (hκ.le.trans hReserve.le) (hκcap.trans (min_le_right _ _))
      K 0 dirs hd hSlots keep (word V) (fun _ => 1) ((r+1 : ℂ)⁻¹) hVStrong
  have hVariation : Tendsto (fun L => mass L (torus L - plane)) l (𝓝 0) :=
    hVar i j z z₀ hz hzLim κ hκ.le (hReserve.le.trans (hκcap.trans (min_le_left _ _)))
      K 0 dirs hd hPos keep ((r+1 : ℂ)⁻¹) (fun L => word (U L)) (word V)
      cap hcap hV hBounds hDiff
  letI : Nonempty (Slots K.degree m) := ⟨.inl ⟨0,K.degree_pos⟩⟩
  letI : IsFiniteMeasure plane.variation := ⟨by
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ'
      (hκ.le.trans hReserve.le) (R • y)).trans_lt hStrong⟩
  letI (L : Side) : IsFiniteMeasure (torus L).variation := by
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI (k : Fin (r+1)) : IsFiniteMeasure (word (U L) k).variation := hU L k
    let G := selectedTorusGeometryAtRatio D (z L.val) j L.val
    let β (k : Fin (r+1)) := Prod.fst ∘ (p.1 k).2
    let χ (k : Fin K.pairs) := (β (K.pick (.inl k)).1 (K.pick (.inl k)).2).1
    let ψ (k : Fin K.pairs) := (β (K.pick (.inr (.inl k))).1 (K.pick (.inr (.inl k))).2).1
    change IsFiniteMeasure (K.coefficient G 0 dirs keep (word (U L)) (fun _ => 1)
      ((r+1 : ℂ)⁻¹)).variation
    rw [nativePositionSubsetCoefficient_eq_scaledHistorySum]
    exact nativeWindow_finsetSum_finiteVariation _ _ fun H => by
      letI := (auxiliaryPlacedHistory_integral_atRatio D L.val L.property (z L.val) j
        K.occurrences K.pick H 0 χ ψ dirs keep (.inl ⟨0,K.degree_pos⟩)
        (word (U L)) 1 (fun _ => 0) measurable_const 0 (fun _ => by simp)).1
      infer_instance
  have hUT : ∀ᶠ L in l, mass L (torus L) < ⊤ := by
    apply Eventually.of_forall
    intro L
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    obtain ⟨B, _, hB⟩ := referencePlanar_torusSteinerWeight_bounded
      (I := Slots K.degree m) (R*(T L).val) κ
    change (∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x)
      ∂(torus L).variation) < ⊤
    refine (lintegral_mono fun x => hB (R • x)).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hT : Tendsto (fun L => (T L).val) l atTop :=
    (tendsto_comap : Tendsto (Subtype.val : Side → ℝ) l atTop).const_mul_atTop
      (packet7InitialRadius_half_pos D)
  exact trim.normalized_weightedVariation_tendsto_of_input K.degree_pos b
    T hT R κ κ' hR hκ hReserve torus plane hStrong hUT hVariation a a₀ ha ha₀

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
