-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedOwnerSeries
public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack

/-! # A strong spatial price on the plane pretrim cuts -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At arbitrary source order the signed grouped plane cut obeys the
same retained price as its finite-period evaluations. -/
theorem packet9RouteB_groupedPlaneLabelMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a : ℝ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 0 < a →
        ∀ (U : SelectedPlaneWords) {r m : ℕ} (col : Fin m → Fin 3)
          (alloc : Fin m → Fin (r+1)) (p : Fin (r+1) → SelectedScalarInputWord)
          (cut : FiniteWindowPositiveCut p),
          let K := finiteWindowGroupedCut p cut
          let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p k).2)
          let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z)
            0 (fun k => selectedPlaneDirections ∘ (p k).2) (finiteWindowAllocationSlots alloc)
            (fun k => U (p k).1.val (finiteWindowAllocationDegree alloc k) (p k).2
              (fun l => col ((finiteWindowAllocationSlots alloc).symm ⟨k,l⟩)))
            (fun _ => 1) ((r+1 : ℂ)⁻¹)
          let mass : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,l,β,c⟩ =>
            ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U f l β c).variation
          (∀ k, mass (finiteWindowAllocatedInputIndex col alloc k (p k)) < ⊤) →
          nativePositionPlaneLabelMass κ a R dirs plane ≤
            finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p cut := by
  obtain ⟨B,Γ,κ₁,hB,hΓ,hκ₁,H⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  obtain ⟨κ₂,hκ₂,hLim⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto_of_movingRatio P
  refine ⟨B,Γ,min κ₁ κ₂,hB,hΓ,lt_min hκ₁ hκ₂,?_⟩
  intro i z κ a j D R hκ hκ₀ hz ha U r m col alloc p cut K₀ dirs₀ plane₀ mass hMass
  let K := finiteWindowGroupedCut p cut
  let dirs := K.directions fun k => selectedPlaneDirections ∘ (p k).2
  let keep := finiteWindowAllocationSlots alloc
  let q k := finiteWindowAllocatedInputIndex col alloc k (p k)
  let w k := U (p k).1.val (finiteWindowAllocationDegree alloc k) (p k).2
    (fun l => col (keep.symm ⟨k,l⟩))
  let row (G : NativePositionShellGeometry) :=
    K.coefficient G 0 (fun k => selectedPlaneDirections ∘ (p k).2) keep w
      (fun _ => 1) ((r+1 : ℂ)⁻¹)
  let plane := row (nativePositionShellGeometryPAtRatio D j z)
  let price := finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p cut
  let S := {L : ℝ // 0 < L}
  let l : Filter S := comap Subtype.val atTop
  letI : l.NeBot := comap_val_atTop_neBot
  let T (L : S) : Ioi (0 : ℝ) :=
    ⟨packet7InitialRadius D/2*L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  let tor (L : S) :=
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    row (selectedTorusGeometryAtRatio D z j L.val)
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hScale : Tendsto (fun L : S => (T L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  let (k : Fin (r+1)) : Nonempty (Slots (p k).1.val (finiteWindowAllocationDegree alloc k)) :=
    ⟨.inl ⟨0,(p k).1.property.2⟩⟩
  have hW (k : Fin (r+1)) : (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(w k).variation) < ⊤ :=
    hMass k
  letI (k : Fin (r+1)) : IsFiniteMeasure (w k).variation := ⟨by
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y)).trans_lt (hW k)⟩
  have hVar := hLim i j (fun _ => z) z hz tendsto_const_nhds K 0
    (fun k => selectedPlaneDirections ∘ (p k).2)
    (fun k k' => selectedPlaneDirections_length_le_two ((p k).2 k'))
    keep
    (fun k => inferInstance) w (fun _ => 1) ((r+1 : ℂ)⁻¹)
    κ hκ (hκ₀.trans (min_le_right ..)) hW
  let spatial (L : S) : Pos K.degree m → ℝ≥0∞ :=
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    referenceUV_torusSteinerWeight (R*(T L).val) κ
  have hTor : Tendsto (fun L : S => ∫⁻ y, spatial L (R • y) ∂(tor L-plane).variation)
      l (𝓝 0) := hVar
  let : Nonempty (Slots K.degree m) := ⟨.inl ⟨0,K.degree_pos⟩⟩
  have hUnweighted : Tendsto (fun L : S => (plane-tor L).variation univ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTor
      (fun _ => zero_le) fun L => ?_
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    rw [show plane-tor L = -(tor L-plane) by abel,
      VectorMeasure.variation_neg, ← lintegral_one]
    exact lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le (R*(T L).val) κ hκ (R • y)
  let e := ENNReal.ofReal (a^K.degree * (Real.sqrt R)^K.degree *
    R^(ordinaryJetOrder dirs+m) / R^2)
  have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr (by
    positivity : 0 < a^K.degree * (Real.sqrt R)^K.degree *
      R^(ordinaryJetOrder dirs+m) / R^2)).ne'
  have he' : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBound : ∀ᶠ L in l, (∫⁻ y, spatial L (R • y) ∂(tor L).variation) ≤ e⁻¹*price := by
    have hs := ((tendsto_const_mul_atTop_of_pos hR).2
      (tendsto_comap : Tendsto (Subtype.val : S → ℝ) l atTop)).eventually_ge_atTop 1
    filter_upwards [hs] with L hL
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    have hBoundWord (k : Fin (r+1)) : torusReceivingWordMass (T L).val κ j U (q k) ≤ mass (q k) := by
      change (∫⁻ y, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • y) ∂(w k).variation) ≤ _
      exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar (R*(T L).val) κ hκ (R • y)
    have h := H i z κ a j L.val L.property hκ (hκ₀.trans (min_le_left ..))
      (hz.le.trans (by norm_num)) hL ha.le U mass col alloc p cut hMass hBoundWord
    have hp : e*(∫⁻ y, spatial L (R • y) ∂(tor L).variation) ≤ price := h.2
    calc
      _ = e⁻¹*(e*(∫⁻ y, spatial L (R • y) ∂(tor L).variation)) :=
        (ENNReal.inv_mul_cancel_left he he').symm
      _ ≤ _ := mul_le_mul' le_rfl hp
  have hLimit := finiteWindowPlaneSteiner_mass_le_of_periodVariation T hScale R κ hR hκ tor (plane)
    hUnweighted (e⁻¹*price) hBound
  change e*(∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(plane).variation) ≤ price
  exact (mul_le_mul' le_rfl hLimit).trans_eq (ENNReal.mul_inv_cancel_left he he')

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
