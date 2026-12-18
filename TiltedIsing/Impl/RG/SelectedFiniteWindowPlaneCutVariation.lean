-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import TiltedIsing.Impl.Reference.PlanePrescribedVertexTelescope

/-! # Weighted stability of a prescribed planar cut -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a fixed positive retained cut, the plane coefficient is bounded
by a product of incoming masses uniformly on the closed ratio disc.
The constant is chosen before the input measures and the prescribed ratio. -/
theorem selectedPositionPlaneRetainedSubset_mass_le_product_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hg : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/4)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        (∀ k, Nonempty (Fin (f k) ⊕ Fin (src k))) →
        ∀ (keep : Fin m → Σ k, Fin (src k)) (scale : Fin (r+1) → ℂ) (factor : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (z : ℂ), ‖z‖ ≤ 1/4 →
        ∀ (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ),
        let M k := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ k, M k < ⊤) →
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂
          (K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keep U scale factor).variation) ≤
          (∏ k, M k) * C := by
  classical
  obtain ⟨B₀, κ₁, _, hκ₁, hBase⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  obtain ⟨B₁, κ₂, hB₁, hκ₂, hShift⟩ := selectedPositionPlaneRetainedSubset_weightedDifference_of_inputMass P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j hg κ hκ hcap r m f src β K root dirs hd hSlots keep scale factor D R
  let n := (∑ h : Fin K.pairs, (dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2).length) +
    ∑ h : Fin K.pairs, (dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2).length
  let τ := (Nat.card (JetKernelOneStepAssignedWickTrees (fun k => f k - (K.slots k).card)) : ℝ≥0∞)
  let α := ‖factor * (r.factorial : ℂ)⁻¹ * ∏ k, scale k ^ (f k / 2)‖ₑ
  let F (B : ℝ) := ENNReal.ofReal ((B/R)^r * ((384/Real.pi^2)*R)^(K.pairs-r) * (2*R)^n)
  let C₀ := τ * (α * F B₀)
  let C₁ := τ * (α * (ENNReal.ofReal (5*(r : ℝ)+8) * F B₁))
  have hα : α < ⊤ := enorm_lt_top
  have h₀ : C₀ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top hα ENNReal.ofReal_lt_top)
  have h₁ : C₁ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top hα (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  refine ⟨C₁+C₀, ENNReal.add_lt_top.mpr ⟨h₁,h₀⟩, ?_⟩
  intro z hz U M hM
  let z₀ := nativeStepRatio D g j
  let ν (a : ℂ) := K.coefficient (nativePositionShellGeometryPAtRatio D j a) root dirs keep U scale factor
  let Wout (x : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • x)
  have hB : (∫⁻ x, Wout x ∂(ν z₀).variation) ≤ (∏ k, M k) * C₀ :=
    (hBase i g j (hg.trans (by norm_num)) κ hκ (hcap.trans (min_le_left _ _))
      K root dirs hd hSlots keep U scale factor hM).2
  have hNorm : ‖z-z₀‖ ≤ 1 := by
    calc
      ‖z-z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le _ _
      _ ≤ 1/4 + 1/4 := add_le_add hz hg
      _ ≤ 1 := by norm_num
  have hShiftBound := hShift i g j z z₀ hg hz hg κ hκ (hcap.trans (min_le_right _ _))
    K root dirs hd hSlots keep U scale factor hM
  have hS : (∫⁻ x, Wout x ∂(ν z - ν z₀).variation) ≤ (∏ k, M k) * C₁ := by
    refine hShiftBound.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)))
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hNorm)) le_rfl
  change (∫⁻ x, Wout x ∂(ν z).variation) ≤ (∏ k, M k) * (C₁+C₀)
  have hTri : (∫⁻ x, Wout x ∂(ν z).variation) ≤
      (∫⁻ x, Wout x ∂(ν z - ν z₀).variation) + (∫⁻ x, Wout x ∂(ν z₀).variation) := by
    conv_lhs => rw [← sub_add_cancel (ν z) (ν z₀)]
    exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
  exact hTri.trans ((add_le_add hS hB).trans_eq (mul_add _ _ _).symm)

/-- The signed planar cut is continuous in its incoming ratio and word
measures at fixed depth, in the same spatial weight used for those inputs. -/
theorem selectedPositionPlaneRetainedSubset_weightedVariation_tendsto_of_movingInput_and_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hg : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/4)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
        (∀ k, Nonempty (Fin (f k) ⊕ Fin (src k))) →
      ∀ (keep : Fin m → Σ k, Fin (src k)) (scale : Fin (r+1) → ℂ) (factor : ℂ)
        {ι : Type} (l : Filter ι) (z : ι → ℂ) (z₀ : ℂ) (hz₀ : ‖z₀‖ ≤ 1/4)
        (U : ι → ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
        (V : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
        (cap : ℝ≥0∞), cap < ⊤ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let M {p q : ℕ} (μ : VectorMeasure ((Fin p ⊕ Fin q) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      let ν (a : ℂ) (Y : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
        K.coefficient (nativePositionShellGeometryPAtRatio D j a) root dirs keep Y scale factor
      Tendsto z l (𝓝 z₀) → (∀ᶠ x in l, ‖z x‖ ≤ 1/4) →
      (∀ k, M (V k) ≤ cap) → (∀ᶠ x in l, ∀ k, M (U x k) ≤ cap) →
      (∀ k, Tendsto (fun x => M (U x k - V k)) l (𝓝 0)) →
      Tendsto (fun x => M (ν (z x) (U x) - ν z₀ V)) l (𝓝 0) := by
  classical
  obtain ⟨κ₁, hκ₁, hMass⟩ := selectedPositionPlaneRetainedSubset_mass_le_product_atRatio P
  obtain ⟨B, κ₂, _, hκ₂, hRatio⟩ :=
    selectedPositionPlaneRetainedSubset_weightedDifference_of_inputMass P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j hg κ hκ hcap r m f src β K root dirs hd hSlots keep scale factor
    ι l z z₀ hz₀ U V cap hCap D R M ν hzLim hz hV hU hDiff
  obtain ⟨C, hC, hControl⟩ := hMass i g j hg κ hκ (hcap.trans (min_le_left _ _))
    K root dirs hd hSlots keep scale factor
  have finiteVariation (k : Fin (r+1)) (X : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      (hX : M X < ⊤) : IsFiniteMeasure X.variation := by
    let := hSlots k
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y)).trans_lt hX
  let (k : Fin (r+1)) : IsFiniteMeasure (V k).variation := finiteVariation k _ ((hV k).trans_lt hCap)
  let E (x : ι) := ∑ k, cap^r * M (U x k - V k)
  have hELim : Tendsto E l (𝓝 0) := by
    simpa only [E, mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ =>
        ENNReal.Tendsto.const_mul (hDiff k) (Or.inr (ENNReal.pow_ne_top hCap.ne)))
  have hUpper : Tendsto (fun x => E x * C) l (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hELim (Or.inr hC.ne)
  have hInputLim : Tendsto (fun x => M (ν (z x) (U x) - ν (z x) V)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hz,hU] with x hx hU'
    let (k : Fin (r+1)) : IsFiniteMeasure (U x k).variation :=
      finiteVariation k _ ((hU' k).trans_lt hCap)
    let Y (i k : Fin (r+1)) := if k = i then U x k - V k else if k < i then U x k else V k
    have hFin (i k : Fin (r+1)) : M (Y i k) < ⊤ := by
      by_cases h : k = i
      · rw [show Y i k = U x k - V k from if_pos h]
        refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
        rw [lintegral_add_measure]
        exact ENNReal.add_lt_top.mpr ⟨(hU' k).trans_lt hCap,(hV k).trans_lt hCap⟩
      · by_cases hk : k < i
        · simpa only [Y, if_neg h, if_pos hk] using (hU' k).trans_lt hCap
        · simpa only [Y, if_neg h, if_neg hk] using (hV k).trans_lt hCap
    have hOne (i : Fin (r+1)) : (∏ k, M (Y i k)) ≤ cap^r * M (U x i - V i) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), show Y i i = U x i - V i by simp [Y]]
      apply mul_le_mul' _ le_rfl
      calc
        (∏ k ∈ Finset.univ.erase i, M (Y i k)) ≤ ∏ _k ∈ Finset.univ.erase i, cap := by
          apply Finset.prod_le_prod
          intro k hk
          have hki := (Finset.mem_erase.mp hk).1
          by_cases h : k < i
          · simpa only [Y, if_neg hki, if_pos h] using hU' k
          · simpa only [Y, if_neg hki, if_neg h] using hV k
        _ = cap^r := by simp
    have hEq : ν (z x) (U x) - ν (z x) V = ∑ k, ν (z x) (Y k) :=
      selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum
        P i g j (z x) hg hx K root dirs hd hSlots keep (U x) V scale factor κ hκ
          (fun k => (hU' k).trans_lt hCap) (fun k => (hV k).trans_lt hCap)
    rw [hEq]
    calc
      _ ≤ ∑ k, M (ν (z x) (Y k)) :=
        referenceUV_weightedVariation_finsetSum_le Finset.univ (fun k => ν (z x) (Y k)) _
      _ ≤ ∑ k, (cap^r * M (U x k - V k)) * C := by
        exact Finset.sum_le_sum fun k _ =>
          (hControl (z x) hx (Y k) (hFin k)).trans (mul_le_mul' (hOne k) le_rfl)
      _ = E x * C := (Finset.sum_mul _ _ _).symm
  let n := (∑ h : Fin K.pairs, (dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2).length) +
    ∑ h : Fin K.pairs, (dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2).length
  let τ := (Nat.card (JetKernelOneStepAssignedWickTrees (fun k => f k - (K.slots k).card)) : ℝ≥0∞)
  let α := ‖factor * (r.factorial : ℂ)⁻¹ * ∏ k, scale k ^ (f k / 2)‖ₑ
  let C' := ((∏ k, M (V k)) * (τ * α)) *
    ENNReal.ofReal ((B/R)^r * ((384/Real.pi^2)*R)^(K.pairs-r) * (2*R)^n)
  have hC' : C' ≠ ⊤ := by
    dsimp only [C']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.prod_ne_top fun k _ => (hV k).trans_lt hCap |>.ne)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top)) ENNReal.ofReal_ne_top
  have hNorm : Tendsto (fun x => ‖z x - z₀‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hzLim.sub (tendsto_const_nhds (x := z₀))).norm
  have hAux : Tendsto (fun x => ENNReal.ofReal ((5*(r : ℝ)+8)*‖z x - z₀‖)) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hNorm.const_mul (5*(r : ℝ)+8))
  have hRatioLim : Tendsto (fun x => M (ν (z x) V - ν z₀ V)) l (𝓝 0) := by
    have hAux' : Tendsto (fun x => C' * ENNReal.ofReal ((5*(r : ℝ)+8)*‖z x - z₀‖)) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hAux (Or.inr hC')
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAux'
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hz] with x hx
    refine (hRatio i g j (z x) z₀ hg hx hz₀ κ hκ (hcap.trans (min_le_right _ _))
      K root dirs hd hSlots keep V scale factor (fun k => (hV k).trans_lt hCap)).trans_eq ?_
    dsimp only [C', τ, α, n]
    ac_rfl
  have hSum := hInputLim.add hRatioLim
  rw [zero_add] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) (fun x => ?_)
  change M (ν (z x) (U x) - ν z₀ V) ≤ M (ν (z x) (U x) - ν (z x) V) + M (ν (z x) V - ν z₀ V)
  conv_lhs => rw [← sub_add_sub_cancel (ν (z x) (U x)) (ν (z x) V) (ν z₀ V)]
  exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)

end TiltedIsing.Impl.Reference.Packet7R1
