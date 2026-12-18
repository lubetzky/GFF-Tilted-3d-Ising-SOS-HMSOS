-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackDiagonal
import TiltedIsing.Impl.RG.RouteBReferenceReceivingSizes
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep

/-! # Positive variation bounds for the two incoming marked columns -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem markedTrack_mass_smul {I : Type*} (f : I → ℕ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (a : ℂ) (κ ρ R : ℝ) :
    nativeJetPlaneFamilyMass f κ ρ R R dirs (a • U) =
      ‖a‖ₑ * nativeJetPlaneFamilyMass f κ ρ R R dirs U := by
  simp only [nativeJetPlaneFamilyMass, Pi.smul_apply, VectorMeasure.variation_smul,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun l => by ac_rfl

/-- The weighted pair has finite variation at the incoming native price.
Its two sums use the original addresses of the restored marked columns. -/
theorem routeB_receivingTrack_columnPair_mass_of_tracks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (a : ℤˣ → ℂ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hMark : ∀ w : ℤˣ, routeB_nativeRestoredTrackAt D g w κ ρ V j) :
    let R := ((2 : ℝ)^j)⁻¹
    let M (w : ℤˣ) := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativePositionSumWordLabels (M (-1)) (M 1)
    let Y (w : ℤˣ) := a w • routeB_nativeRestoredPlaneTrack D g w V j
    let U := nativePositionSumWords (Y (-1)) (Y 1)
    nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (U 1) < ⊤ := by
  intro R M L Y U
  have hMass (w : ℤˣ) :
      nativeJetPlaneFamilyMass ((M w).degree 1) κ ρ R R ((M w).directions 1) (Y w 1) < ⊤ := by
    obtain ⟨_, _, hW, _, _⟩ := hMark w
    have he := markedTrack_mass_smul ((M w).degree 1) ((M w).directions 1)
      (routeB_nativeRestoredPlaneTrack D g w V j 1) (a w) κ ρ R
    exact he.trans_lt (ENNReal.mul_lt_top enorm_lt_top hW)
  unfold nativeJetPlaneFamilyMass
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  exact ENNReal.add_lt_top.mpr ⟨hMass (-1), hMass 1⟩

/-- For the probe pairing, the field divisor costs at most a factor two
in the incoming price of the already weighted columns. -/
theorem routeB_receivingTrack_columnPair_size_of_tracks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (a : ℤˣ → ℂ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hκ : 0 ≤ κ) (hρ : 2 ≤ ρ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/201)
    (hMark : ∀ w : ℤˣ, routeB_nativeRestoredTrackAt D g w κ ρ V j)
    {T : ℝ} (hT : 0 ≤ T) :
    let M (w : ℤˣ) := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativePositionSumWordLabels (M (-1)) (M 1)
    let Y (w : ℤˣ) := a w • routeB_nativeRestoredPlaneTrack D g w V j
    let U := nativePositionSumWords (Y (-1)) (Y 1)
    let Z l := (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2) • markedPush (L.degree 1) (U 1) l
    PlaneLabelSizeData D (L.degree 1) (L.directions 1) Z T := by
  intro M L Y U Z
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hζ : ‖(nativeDivisor D g j)⁻¹‖ ≤ 2 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans (by norm_num)
  have hRoot : 1 * Real.sqrt ‖(nativeDivisor D g j)⁻¹‖ ≤ ρ := by
    rw [one_mul]
    exact (Real.sqrt_le_sqrt hζ).trans
      ((Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 2 ≤ 2).trans hρ)
  have hM := routeB_receivingTrack_columnPair_mass_of_tracks D g j κ ρ a V hMark
  have hNormalized := (nativePositionPlane_smul_familyMass_le L 1 κ 1 ρ R (by norm_num) hR
    (nativeDivisor D g j)⁻¹ hRoot U).trans_lt hM
  have hDirs (l : _) (k : Fin (L.degree 1 l)) : (L.directions 1 l k).length ≤ 2 := by
    obtain ⟨_, hL, _⟩ := hMark (-1)
    obtain ⟨_, hR, _⟩ := hMark 1
    rcases l with l | l
    · exact hL l k
    · exact hR l k
  have hSize := routeB_markedReceivingSize_of_mass D (L.degree 1) (L.directions 1)
    (fun l => (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2) • U 1 l)
    hκ le_rfl hR hT hDirs hNormalized
  have hZ : Z = markedPush (L.degree 1)
      (fun l => (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2) • U 1 l) := by
    funext l
    exact (VectorMeasure.map_smul _).symm
  rw [hZ]
  exact hSize

end TiltedIsing.Impl.Reference.Packet7R1
