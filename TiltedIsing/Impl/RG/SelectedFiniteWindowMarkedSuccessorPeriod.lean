-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedEngineeringVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedBranchPeriod
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm

/-! # The physical-period limit of the signed one-mark receiving table -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor

open TiltedIsing.Impl.Reference Packet7R1

private theorem dirac_periodVariation_eq {f : ℕ} (T κ R : ℝ) [Fact (0 < R*T)] (a b : ℂ) :
    (∫⁻ x : Pos f 1, referenceUV_torusSteinerWeight (R*T) κ (R • x)
      ∂(VectorMeasure.dirac (0 : Pos f 1) a - VectorMeasure.dirac 0 b).variation) = ‖a-b‖ₑ := by
  letI : Nonempty (Slots f 1) := ⟨.inr 0⟩
  have hSub : VectorMeasure.dirac (0 : Pos f 1) a - VectorMeasure.dirac 0 b =
      VectorMeasure.dirac 0 (a-b) := by
    ext F hF
    by_cases h : (0 : Pos f 1) ∈ F
    · simp only [VectorMeasure.sub_apply, VectorMeasure.dirac_apply_of_mem hF h]
    · simp only [VectorMeasure.sub_apply, VectorMeasure.dirac_apply_of_notMem h, sub_zero]
  let W (x : Pos f 1) := referenceUV_torusSteinerWeight (R*T) κ (R • x)
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
    (measurable_const_smul R)
  have hZero : W 0 = 1 := by
    dsimp only [W]
    rw [smul_zero, referenceUV_torusSteinerWeight_zero]
  change (∫⁻ x, W x ∂(VectorMeasure.dirac (0 : Pos f 1) a - VectorMeasure.dirac 0 b).variation) = _
  rw [hSub, VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hW, hZero]
  simp [enorm_eq_nnnorm]

/-- Each row of the cutoff-free physical one-mark successor converges
to the corresponding signed plane row, including each aggregate atom. -/
theorem row_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ κ' : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ →
      ∀ (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
        (col : Fin 1 → Fin 3) (z : ℝ → ℂ) (z₀ : ℂ)
        (a : {L : ℝ // 0 < L} → ℂ) (a₀ : ℂ),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let alloc (p : Cut) : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
      let word (Y : SelectedPlaneWords) (p : Cut) (k : Fin (p.1+1)) :=
        Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree (alloc p) k) (p.2.2.1 k).2
          (fun v => col ((finiteWindowAllocationSlots (alloc p)).symm ⟨k,v⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let G (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        selectedTorusGeometryAtRatio D (z L.val) j L.val
      let H (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        nativePositionTrimGeometryT (T L).val R hR
      let G₀ := nativePositionShellGeometryPAtRatio D j z₀
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      1+a₀ ≠ 0 → Tendsto a l (𝓝 a₀) →
      (∀ L p k, IsFiniteMeasure (word (U L) p k).variation) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p, ∃ cap : ℝ≥0∞, cap < ⊤ ∧ ∀ᶠ L in l, ∀ k,
        mass L (word (U L) p k) ≤ cap ∧ mass L (word V p k) ≤ cap) →
      (∀ p k, Tendsto (fun L => mass L (word (U L) p k - word V p k)) l (𝓝 0)) →
      ∀ (e : Cut → ℝ≥0∞), (∑' p, e p) < ⊤ →
      (∀ᶠ L in l, ∀ lab p, ‖finiteWindowMarkedContactAt (G L) (H L) (1+a L) (U L) col lab p‖ₑ ≤ e p) →
      ∀ p : Row, Tendsto (fun L =>
        letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
          ∂(row (G L) (H L) (1+a L) (U L) col p -
            row G₀ nativePositionTrimGeometryP (1+a₀) V col p).variation) l (𝓝 0) := by
  obtain ⟨κ₁,hκ₁,hBranch⟩ := finiteWindowGroupedTrimBranch_tendsto_of_movingWords P
  obtain ⟨κ₂,hκ₂,hContact⟩ := finiteWindowMarkedContact_sum_tendsto_of_movingWords P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j κ κ' hκ hReserve hκcap U V col z z₀ a a₀ D Side l R hR T alloc word mass G H G₀
    hg hz₀ hz ha₀ ha hU hV hV' hBounds hDiff e he hPrice p
  rcases p with ⟨p,t⟩ | lab
  · obtain ⟨cap,hcap,hBound⟩ := hBounds p
    exact hBranch i g j κ κ' hκ hReserve (hκcap.trans (min_le_left _ _)) U V
      (show 1 ≤ 2 by decide) p.2.2 col (alloc p) cap hcap.ne z z₀ hz₀ hz
      hg (fun L => hU L p) (hV p) (hV' p) hBound (hDiff p) a a₀ ha₀ ha t
  · have hAmp := (hContact i g j κ κ' hκ.le hReserve (hκcap.trans (min_le_right _ _))
        U V col z z₀ (fun L => 1+a L) (1+a₀) hg hz₀ hz ha₀ (tendsto_const_nhds.add ha)
        hV hV' hBounds hDiff e he hPrice lab).2
    have hNorm := (hAmp.sub (tendsto_const_nhds (x :=
      ∑' p, finiteWindowMarkedContactAt G₀ nativePositionTrimGeometryP (1+a₀) V col lab p))).enorm
    rw [sub_self, enorm_zero] at hNorm
    refine hNorm.congr fun L => ?_
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    exact (dirac_periodVariation_eq (T L).val κ (R/2) _ _).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor
