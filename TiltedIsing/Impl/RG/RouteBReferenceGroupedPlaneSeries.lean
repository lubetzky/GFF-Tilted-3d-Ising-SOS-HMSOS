-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedPlanePrice

/-! # Degree sums of the connected grouped plane coefficients -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The connected plane cuts at any fixed ordered colour list have a
summable degree mass at the retained field price. Incoming and outgoing
prices share one Steiner exponent and one shell scale. -/
theorem packet9RouteB_groupedConnectedPlaneMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A δ : ℝ) (j M m : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 0 < a → 0 < δ →
        a + 4*Real.sqrt Γ ≤ A → m ≤ M →
        ∀ (U : SelectedPlaneWords) (col : Fin m → Fin 3),
          let t := ENNReal.ofReal (2*(B/Γ))
          let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
          t * E ≤ (2 : ℝ≥0∞)⁻¹ →
          ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
            (∑' (n : ℕ) (alloc : Fin m → Fin (n+2))
                (p : Fin (n+2) → SelectedScalarInputWord) (cut : FiniteWindowPositiveCut p),
              let K := finiteWindowGroupedCut p cut
              let dirs (k : Fin (n+2)) := selectedPlaneDirections ∘ (p k).2
              let keep := finiteWindowAllocationSlots alloc
              let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 dirs keep
                (fun k => U (p k).1.val (finiteWindowAllocationDegree alloc k) (p k).2
                  (fun l => col (keep.symm ⟨k,l⟩))) (fun _ => 1) ((((n+1 : ℕ) : ℂ) + 1)⁻¹)
              nativePositionPlaneLabelMass κ a R (K.directions dirs) plane) ≤
            32 * (2 : ℝ≥0∞)^(m+2) * (t * E^2) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, H⟩ := packet9RouteB_groupedPlaneLabelMass_le P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i z κ a A δ j M m D R hκ hCap hz ha hδ hRes hm U col t E hSmall
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < a + 4*Real.sqrt Γ) hRes
  have hR : 0 < R := by dsimp [R]; positivity
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by
    exact mul_pos (by norm_num) (div_pos hB (zero_lt_one.trans_le hΓ)))).ne'
  have hE : E < ⊤ := by
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top ht] at hSmall
    exact (not_le_of_gt (by norm_num : (2 : ℝ≥0∞)⁻¹ < ⊤)) hSmall
  let mass : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,l,β,c⟩ =>
    ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U f l β c).variation
  have hMass (f l : ℕ) (β : Fin f → SelectedPlaneLeg) (c : Fin l → Fin 3)
      (hf : Even f) (hf' : 0 < f) (hl : l ≤ M) : mass ⟨f,l,β,c⟩ < ⊤ := by
    let e := (A * Real.sqrt R)^f * R^((∑ v, (selectedPlaneDirections (β v)).length)+l) /
      R^2 * δ^l / l.factorial
    have he : 0 < e := by dsimp [e]; positivity
    have h := (ENNReal.le_tsum (⟨f,l,β,c⟩ : PlaneInputIndex)).trans_lt hE
    change boundedSourceInputActivity M κ A δ j U ⟨f,l,β,c⟩ < ⊤ at h
    rw [boundedSourceInputActivity, ite_eq_left ⟨hf,hf',hl⟩] at h
    change ENNReal.ofReal e * mass ⟨f,l,β,c⟩ < ⊤ at h
    by_contra! hTop
    rw [top_le_iff.mp hTop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr he).ne'] at h
    exact (lt_irrefl _) h
  have hCut (n : ℕ) (alloc : Fin m → Fin (n+2))
      (p : Fin (n+2) → SelectedScalarInputWord) (cut : FiniteWindowPositiveCut p) :
      let K := finiteWindowGroupedCut p cut
      let dirs (k : Fin (n+2)) := selectedPlaneDirections ∘ (p k).2
      let keep := finiteWindowAllocationSlots alloc
      let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 dirs keep
        (fun k => U (p k).1.val (finiteWindowAllocationDegree alloc k) (p k).2
          (fun l => col (keep.symm ⟨k,l⟩))) (fun _ => 1) ((((n+1 : ℕ) : ℂ) + 1)⁻¹)
      nativePositionPlaneLabelMass κ a R (K.directions dirs) plane ≤
        finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p cut := by
    apply H i z κ a j hκ hCap hz ha U col alloc p cut
    intro k
    have hSource : finiteWindowAllocationDegree alloc k ≤ m := by
      simpa only [finiteWindowAllocationDegree, Fintype.card_fin] using
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
          Fintype.card {l : Fin m // alloc l = k} ≤ Fintype.card (Fin m))
    exact hMass _ _ _ _ (p k).1.property.1 (p k).1.property.2 (hSource.trans hm)
  have hPrices := packet9RouteB_groupedRetainedPrice_series_le hm j κ a A B Γ δ
    ha.le hB.le hΓ hδ.le hRes U col hSmall
  refine le_trans ?_ hPrices
  exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n =>
    ENNReal.tsum_le_tsum fun alloc => ENNReal.tsum_le_tsum fun p =>
      ENNReal.tsum_le_tsum fun cut => hCut n alloc p cut)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
