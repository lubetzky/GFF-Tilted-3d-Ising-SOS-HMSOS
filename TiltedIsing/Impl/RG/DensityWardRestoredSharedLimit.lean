-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardRestoredSharedTrack
public import TiltedIsing.Impl.Reference.NativeColumnRestoredPlaneStep
import Mathlib.Tactic

/-! # Joint fixed-depth convergence of the restored Ward rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open Filter MeasureTheory TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open scoped ENNReal Topology

/-- The two sector limits close under the actual restored shell iteration
once the centered ordinary comparison supplies the small incoming activity.
The hypotheses at depth zero refer to the same seeds as the output tracks. -/
theorem selectedWardRestoredSharedTrack_limits_of_ordinaryComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {a : ℝ // 0 < a}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ ρ : ℝ)
      (ordinary marked : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords ordinary.2) (v : NativePositionWords ordinary.2)
      (x : ℝ → NativePositionWords marked.2) (y : NativePositionWords marked.2),
      let D := packet7C3SelectedChart P i
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := packet7InitialRadius D / 2 * L
      let labels j := (wardRestoredSharedLabels ordinary marked j).2
      let U := wardRestoredSharedTorusTrack ordinary marked D g u x
      let V := wardRestoredSharedPlaneTrack ordinary marked D g v y
      let mass j m := nativeJetPlaneFamilyMass ((labels j).degree m) κ ρ (R j) (R j)
        ((labels j).directions m) (V j m)
      let cmp j m := Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree m) (T L) κ ρ
        (R j) (R j) ((labels j).directions m) (U j L m - V j m)) atTop (𝓝 0)
      0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2 ∧ nativeDivisor D g j ≠ 0 ∧
        ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16) →
      (∀ m l k, (ordinary.2.directions m l k).length ≤ 2) →
      (∀ l k, (marked.2.directions 1 l k).length ≤ 2) →
      (∀ j, mass j 0 ≤ ENNReal.ofReal (1/(8*θ)) ∧ cmp j 0) →
      mass 0 1 < ⊤ → cmp 0 1 → ∀ j m, mass j m < ⊤ ∧ cmp j m := by
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hLimit⟩ :=
    selectedPositionMarkedRestoredShell_tendsto_atTop P
  obtain ⟨θp, Γp, κp, hθp, _, hκp, hPlane⟩ :=
    selectedPositionPlaneColumn_restored_mass_lt_top_of_activity P
  let θ := max θc θp
  let Γ := max Γc Γp
  have hθ : 0 < θ := hθc.trans_le (le_max_left ..)
  have hΓ : 1 ≤ Γ := hΓc.trans (le_max_left ..)
  refine ⟨θ, Γ, min κc κp, hθ, hΓ, lt_min hκc hκp, ?_⟩
  intro i g κ ρ ordinary marked u v x y D R T labels U V mass cmp
    hκ hκcap hρ hGuard hOrdDirs hMarkedDirs hOrd hSeedMass hSeedCmp
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hOrdMass (j : ℕ) : mass j 0 < ⊤ := (hOrd j).1.trans_lt ENNReal.ofReal_lt_top
  have hDirs : ∀ j m l k, ((labels j).directions m l k).length ≤ 2 := by
    intro j
    induction j with
    | zero =>
      intro m
      fin_cases m
      · exact hOrdDirs 0
      · exact hMarkedDirs
    | succ j ih =>
      intro m
      fin_cases m
      · exact nativePositionTrackLabels_directions_length_le_two ordinary
          hOrdDirs (j+1) 0
      · exact nativePositionShellWordLabels_directions_length_le_two (labels j)
          nativePositionLocalWordLabels ih nativePositionLocalWordLabels_directions_length_le_two 1
  have hMarked : ∀ j, mass j 1 < ⊤ ∧ cmp j 1 := by
    intro j
    induction j with
    | zero => exact ⟨hSeedMass, hSeedCmp⟩
    | succ j ih =>
      let Y : NativePositionPlaneWords (labels j) κ ρ (R j) := fun m =>
        ⟨V j m, by fin_cases m <;> first | exact hOrdMass j | exact ih.1⟩
      have hCmp (m : Fin 2) : cmp j m := by
        fin_cases m
        · exact (hOrd j).2
        · exact ih.2
      obtain ⟨X, hX, hXY⟩ := nativePositionWords_comparison_of_sector_limits
        (labels j) T κ ρ (R j) hκ.le hρpos.le (U j) Y hCmp
      have hθcθ : θc ≤ θ := le_max_left ..
      have hθpθ : θp ≤ θ := le_max_right ..
      have hm : (mass j 0).toReal ≤ 1/(8*θ) := by
        have hh := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hOrd j).1
        rwa [ENNReal.toReal_ofReal (by positivity)] at hh
      have hc : (mass j 0).toReal < 1/(4*θc) := hm.trans_lt
        (one_div_lt_one_div_of_lt (by positivity) (by linarith))
      have hp : ENNReal.ofReal θp * mass j 0 ≤ 1/2 := by
        rw [← ENNReal.ofReal_toReal (hOrdMass j).ne, ← ENNReal.ofReal_mul hθp.le,
          ← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
            norm_num]
        apply ENNReal.ofReal_le_ofReal
        calc
          θp * (mass j 0).toReal ≤ θ * (1/(8*θ)) :=
            mul_le_mul hθpθ hm ENNReal.toReal_nonneg hθ.le
          _ ≤ 1/2 := by field_simp; norm_num
      have hρc : 20 * Real.sqrt Γc ≤ ρ := (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_max_left Γc Γp)) (by norm_num)).trans hρ
      have hρp : 16 * Real.sqrt Γp ≤ ρ := (mul_le_mul (by norm_num : (16 : ℝ) ≤ 20)
        (Real.sqrt_le_sqrt (le_max_right Γc Γp)) (Real.sqrt_nonneg _) (by norm_num)).trans hρ
      have hM := hPlane i g j (hGuard j).1 (hGuard j).2.2 κ ρ hκ
        (hκcap.trans (min_le_right ..)) hρpos hρp (labels j) Y
        (Fin.cases (fun _ => 0) (fun _ => nativePositionPlaneMarkedTaylorContact
          (labels j) D g j (V j))) (hDirs j) hp
      have hLim := hLimit i g j (hGuard j).1 (hGuard (j+1)).2.1 (hGuard j).2.2
        (hGuard (j+1)).2.2 κ ρ hκ (hκcap.trans (min_le_left ..)) hρc
        (labels j) (hDirs j) X Y hκ.le hc hXY
      have hR : R (j+1) = R j / 2 := by
        dsimp only [R]
        rw [pow_succ, mul_inv_rev]
        ring
      let out := nativePositionShellWordLabels (labels j) nativePositionLocalWordLabels
      let contacts : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases
        (fun _ => 0) (fun _ => nativePositionPlaneMarkedTaylorContact (labels j) D g j (V j))
      let plane := nativePositionShellRowsP (labels j) nativePositionLocalWordLabels
        D g j (V j) contacts 1
      constructor
      · change nativeJetPlaneFamilyMass (out.degree 1) κ ρ (R j/2) (R j/2)
          (out.directions 1) plane < ⊤ at hM
        rw [← hR] at hM
        exact hM
      · refine hLim.congr' ?_
        filter_upwards [hX, eventually_gt_atTop (0 : ℝ)] with L hL hLpos
        have hT : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hLpos
        have eqX : (fun m => (X L m).val) = U j L := funext hL
        let : Fact (0 < T L) := ⟨hT⟩
        let : Fact (0 < R j * T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
        let Row := ∀ l, VectorMeasure ((Fin (out.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ
        let torus (Z : NativePositionWords (labels j)) : Row :=
          nativePositionShellRowsT_withContacts (labels j) D g j L Z 1
        let next : Row := U (j+1) L 1
        let target : Row := plane
        have hNext : next = torus (U j L) := by
          dsimp only [next, U, wardRestoredSharedTorusTrack]
          rw [dite_eq_left hT]
          rfl
        simp only [dite_eq_left hLpos]
        change nativeJetFamilyMassAt (out.degree 1) (T L) κ ρ (R j/2) (R j/2)
          (out.directions 1) (torus (fun m => (X L m).val) - target) =
          nativeJetFamilyMassAt (out.degree 1) (T L) κ ρ (R (j+1)) (R (j+1))
            (out.directions 1) (next - target)
        rw [eqX, hR, hNext]

  intro j m
  fin_cases m
  · exact ⟨hOrdMass j, (hOrd j).2⟩
  · exact hMarked j

end TiltedIsing.Impl.RG.Weak51.WardMerger
