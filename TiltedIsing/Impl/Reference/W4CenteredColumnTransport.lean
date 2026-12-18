-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4CenteredColumnDifference
public import TiltedIsing.Impl.Reference.NativeColumnIncomingComparison
import TiltedIsing.Impl.Reference.LabelledNorm
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

/-! # Changing the input representation of the centered marked shell -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Two incoming families converging to the same plane family give the
same centered outgoing family in the comparison mass. The subtraction
uses the same calibrated insertion, so this also controls the local atoms. -/
theorem selectedPositionCenteredColumn_difference_tendsto_of_sectorLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := packet7InitialRadius D / 2 * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U U' : ℝ → NativePositionWords labels) (plane : NativePositionPlaneWords labels κ ρ R),
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*θ) →
      (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - (plane m).val)) atTop (𝓝 0)) →
      (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U' L m - (plane m).val)) atTop (𝓝 0)) →
      ∀ (x : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L)) (a : ℂ),
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows (Y : ℝ → NativePositionWords labels) (L : ℝ) :=
        if hT : 0 < T L then
          haveI : Fact (0 < T L) := ⟨hT⟩
          haveI : Fact (0 < R * T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
          nativePositionColumnRowsT labels D g w j L (Y L) (x L) 1
        else 0
      Tendsto (fun L => nativeJetFamilyMassAt (new.degree 1) (T L) κ ρ (R/2) (R/2)
        (new.directions 1) (a • rows U L - a • rows U' L)) atTop (𝓝 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hLip⟩ :=
    selectedPositionCenteredColumn_lipschitz_of_planeActivity_and_comparison P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j D R T hz hζ hin hout κ ρ hκ hcap hρ I labels hDirs U U' plane hOrd hU hU' x a
    new rows
  have hρ₀ : 0 ≤ ρ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (Real.sqrt_nonneg Γ)).trans hρ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let mass (L : ℝ) := nativeJetFamilyMassAt (m := 1) (new.degree 1) (T L) κ ρ (R/2) (R/2)
    (new.directions 1)
  let V (_ : ℝ) : NativePositionWords labels := fun m => (plane m).val
  have hOne (Y : ℝ → NativePositionWords labels)
      (hY : ∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (Y L m - (plane m).val)) atTop (𝓝 0)) :
      Tendsto (fun L => mass L (rows Y L - rows V L)) atTop (𝓝 0) := by
    obtain ⟨packed, hPacked, hLimit⟩ :=
      nativePositionWords_comparison_of_sector_limits labels T κ ρ R hκ.le hρ₀ Y plane hY
    obtain ⟨K, hK⟩ := hLip i g w j hz hζ hin hout κ ρ hκ hcap hρ labels hDirs
      packed plane hκ.le hOrd hLimit x
    have hBound := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLimit.const_mul K)
    simp only [mul_zero, ENNReal.ofReal_zero] at hBound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hPacked, hK] with L hPL hKL
    obtain ⟨hL, hKL⟩ := hKL
    have hT : 0 < T L := mul_pos (half_pos (packet7InitialRadius_pos D)) hL
    have hRT : 0 < (R/2) * T L := mul_pos (half_pos hR) hT
    letI : Fact (0 < T L) := ⟨hT⟩
    letI : Fact (0 < R * T L) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2) * T L) := ⟨hRT⟩
    have hV : (fun m => (nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ.le plane m).val) =
        V L := rfl
    change nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2) (new.directions 1)
      (nativePositionColumnRowsT labels D g w j L (fun m => (packed L m).val) (x L) 1 -
        nativePositionColumnRowsT labels D g w j L
          (fun m => (nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ.le plane m).val)
          (x L) 1) ≤ _ at hKL
    rw [hV, show (fun m => (packed L m).val) = Y L from funext hPL] at hKL
    simpa only [Function.comp_apply, mass, nativeJetFamilyMassAt, dite_eq_left hRT, rows,
      dite_eq_left hT] using hKL
  have hSum := (hOne U hU).add (hOne U' hU')
  rw [add_zero] at hSum
  have hScaled := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) hSum (Or.inr enorm_ne_top)
  rw [mul_zero] at hScaled
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScaled
    (fun _ => bot_le) fun L => ?_
  change mass L (a • rows U L - a • rows U' L) ≤
    ‖a‖ₑ * (mass L (rows U L - rows V L) + mass L (rows U' L - rows V L))
  unfold mass nativeJetFamilyMassAt
  split
  · rename_i hT
    letI : Fact (0 < (R/2)*T L) := ⟨hT⟩
    have hTri := nativeJetFamilyMass_sub_le (new.degree 1) (T L) κ ρ (R/2) (R/2)
      (new.directions 1) (rows U L) (rows V L) (rows U' L)
    have hFlip : nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2)
        (new.directions 1) (rows V L - rows U' L) =
      nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2)
        (new.directions 1) (rows U' L - rows V L) := by
      apply tsum_congr
      intro l
      simp only [nativeJetMass, Pi.sub_apply]
      rw [← neg_sub (rows U' L l) (rows V L l), VectorMeasure.variation_neg]
    change nativeJetFamilyMass _ _ _ _ _ _ _ (rows U L - rows U' L) ≤ _ at hTri
    rw [show (fun l => rows V L l - rows U' L l) = rows V L - rows U' L from rfl, hFlip] at hTri
    rw [← smul_sub]
    simp only [nativeJetFamilyMass, Pi.smul_apply, nativeJetMass_smul_eq, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hTri
  · simp

end TiltedIsing.Impl.Reference.Packet7R1
