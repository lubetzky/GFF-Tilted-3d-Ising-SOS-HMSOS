-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingCut
import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedForwardLimit

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem markedKeep_normalized_tendsto
    {α X : Type*} [MeasurableSpace X] {l : Filter α}
    (w : α → X → ℝ≥0∞) (U : α → VectorMeasure X ℂ) (V : VectorMeasure X ℂ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (hV : ∀ t, (∫⁻ x, w t x ∂V.variation) ≤ B)
    (hDiff : Tendsto (fun t => ∫⁻ x, w t x ∂(U t - V).variation) l (𝓝 0))
    (a : α → ℂ) (a₀ : ℂ) (ha : Tendsto a l (𝓝 a₀)) (ha₀ : 1 + a₀ ≠ 0) (f : ℕ) :
    Tendsto (fun t => ∫⁻ x, w t x ∂(((1+a t)⁻¹^(f/2)) • U t -
      ((1+a₀)⁻¹^(f/2)) • V).variation) l (𝓝 0) := by
  let c (t : α) := (1 + a t)⁻¹ ^ (f/2)
  let c₀ := (1 + a₀)⁻¹ ^ (f/2)
  have hc : Tendsto c l (𝓝 c₀) :=
    ((tendsto_const_nhds.add ha).inv₀ ha₀).pow _
  have hcDiff : Tendsto (fun t => ‖c t - c₀‖ₑ) l (𝓝 0) := by
    simpa only [sub_self, enorm_zero] using (hc.sub (tendsto_const_nhds : Tendsto (fun _ : α => c₀) l (𝓝 c₀))).enorm
  have hSmall : Tendsto (fun t => ‖c t‖ₑ * (∫⁻ x, w t x ∂(U t - V).variation) +
      ‖c t - c₀‖ₑ * B) l (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul hc.enorm (Or.inr ENNReal.zero_ne_top) hDiff
      (Or.inr enorm_lt_top.ne)
    have h₂ := ENNReal.Tendsto.mul_const hcDiff (Or.inr hB)
    simpa only [mul_zero, zero_mul, zero_add] using h₁.add h₂
  change Tendsto (fun t => ∫⁻ x, w t x ∂(c t • U t - c₀ • V).variation) l (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSmall
    (fun _ => zero_le) (fun t => ?_)
  exact (weightedVariation_smul_sub_le (w t) _ _ _ _).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (hV t)))

/-- A positive even field row with at least two sources lies in the
keep branch of the native Taylor selector. -/
theorem packet9MarkedKeep_dimension {f m : ℕ} (dirs : Fin f → List (Fin 2))
    (hf : Even f) (hfpos : 0 < f) (hm : 2 ≤ m) :
    3 ≤ f / 2 + (ordinaryJetOrder dirs + m) := by
  obtain ⟨k, hk⟩ := hf
  omega

/-- An allocated positive-field cut carrying at least two marks converges
through the outgoing field division on the single keep branch, with the
same ordered allocation at the moving period and in the plane. -/
theorem packet9MarkedKeep_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
      {r m : ℕ} (hm : 2 ≤ m) (p : FiniteWindowGroupedCutIndex r) (col : Fin m → Fin 3)
      (alloc : Fin m → Fin (r+1)) (cap : ℝ≥0∞), cap ≠ ⊤ →
      ∀ (z : ℝ → ℂ) (z₀ : ℂ), ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D / 2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let K := finiteWindowGroupedCut p.1 p.2
      let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
      let keep := finiteWindowAllocationSlots alloc
      let word (Y : SelectedPlaneWords) (k : Fin (r+1)) :=
        Y (p.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.1 k).2
          (fun l => col (keep.symm ⟨k,l⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        let : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R * (T L).val) κ (R • x) ∂μ.variation
      let trim := NativePositionTrim.keep
        (packet9MarkedKeep_dimension (K.directions dirs) K.degree_even K.degree_pos hm)
      let torus (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        K.coefficient (selectedTorusGeometryAtRatio D (z L.val) j L.val)
          0 dirs keep (word (U L)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
      let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z₀)
        0 dirs keep (word V) (fun _ => 1) ((r+1 : ℂ)⁻¹)
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V k).variation) < ⊤) →
      (∀ᶠ L in l, ∀ k, mass L (word (U L) k) ≤ cap ∧ mass L (word V k) ≤ cap) →
      (∀ k, Tendsto (fun L => mass L (word (U L) k - word V k)) l (𝓝 0)) →
      ∀ (a : Side → ℂ) (a₀ : ℂ), 1 + a₀ ≠ 0 → Tendsto a l (𝓝 a₀) →
      Tendsto (fun L =>
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        letI : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
        letI : Fact (0 < (R/2) * (T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
        let A := trim.measure (nativePositionTrimGeometryT (T L).val R hR) (torus L) ()
        let B := trim.measure nativePositionTrimGeometryP plane ()
        ∫⁻ x, referenceUV_torusSteinerWeight ((R/2) * (T L).val) κ ((R/2) • x)
          ∂(((1 + a L)⁻¹ ^ (K.degree/2)) • A -
            ((1 + a₀)⁻¹ ^ (K.degree/2)) • B).variation) l (𝓝 0) := by
  obtain ⟨κ₁, hκ₁, hVar⟩ := selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio P
  obtain ⟨κ₂, hκ₂, hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j κ hκ hκcap U V r m hm p col alloc cap hcap z z₀ hz hzLim
    D Side l T R hR K dirs keep word mass trim torus plane hg hV hBounds hDiff a a₀ ha₀ ha
  have hPos (k : Fin (r+1)) := (p.1 k).1.property.2
  have hd (k : Fin (r+1)) (q : Fin (p.1 k).1.val) : (dirs k q).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hSlots (k : Fin (r+1)) : Nonempty (Slots (p.1 k).1.val (finiteWindowAllocationDegree alloc k)) :=
    ⟨.inl ⟨0, hPos k⟩⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (word V k).variation := ⟨by
    letI := hSlots k
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt
      (hV k)⟩
  have hPlaneMass : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂plane.variation) < ⊤ :=
    hPlane i g j z₀ hg hz.le κ hκ (hκcap.trans (min_le_right _ _))
      K 0 dirs hd hSlots keep (word V) (fun _ => 1) ((r+1 : ℂ)⁻¹) hV
  have hVariation : Tendsto (fun L => mass L (torus L - plane)) l (𝓝 0) :=
    hVar i j z z₀ hz hzLim κ hκ (hκcap.trans (min_le_left _ _))
      K 0 dirs hd hPos keep ((r+1 : ℂ)⁻¹) (fun L => word (U L)) (word V)
      cap hcap hV hBounds hDiff
  letI : Nonempty (Slots K.degree m) := ⟨.inl ⟨0, K.degree_pos⟩⟩
  let B := ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂plane.variation
  have hB (L : Side) : mass L plane ≤ B := by
    letI : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
    exact lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar
      (R * (T L).val) κ hκ (R • x)
  have hNormalized := markedKeep_normalized_tendsto (fun (L : Side) (x : Pos K.degree m) =>
    letI : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
    referenceUV_torusSteinerWeight (R * (T L).val) κ (R • x))
    torus plane B hPlaneMass.ne hB hVariation a a₀ ha ha₀ K.degree
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hNormalized
    (fun _ => zero_le) (fun L => ?_)
  letI : Fact (0 < R * (T L).val) := ⟨mul_pos hR (T L).property⟩
  letI : Fact (0 < (R/2) * (T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
  exact lintegral_mono fun x =>
    referencePlanar_scaledTorusSteinerWeight_mono (T L).val (R/2) R κ (T L).property
      (half_pos hR) hR (half_le_self hR.le) hκ x

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
