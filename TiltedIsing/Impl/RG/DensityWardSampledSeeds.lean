-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledColumns
public import TiltedIsing.Impl.RG.DensityTransferUV
public import TiltedIsing.Impl.RG.DensityTransferUVJoint
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.RG.DensityTransferFullSeed
import TiltedIsing.Impl.RG.DensityWardJointTransferSeed
import TiltedIsing.Impl.RG.DensityWardTransferColumns
import TiltedIsing.Impl.Reference.NativeSourceSymmetry

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow.TwoRun

/-- A common selected disc identifies both moving Ward labels with the
native UV cutoff limits and the joint mark with its centered opposite-transfer
limit. These are the seeds of the area-normalized receiving columns. -/
theorem selectedWardSampledSeeds_eq_nativeUVLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ g ∈ ball (0 : ℂ) r, ∀ w₁ w₂ : ℤˣ, ∀ᶠ L : ℝ in atTop,
        let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
        let A (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w₁ w₂ (a n) (a (-n))
        let u w := (L : ℂ)^2 * (packet7C3WardInitialDensity D g w)⁻¹
        (A 0 0).1 = nativeCalibratedInsertion D g w₁ L 0 ∧
        ∃ H : (ℤ × ℤ) → Alg (irDim c L), ∀ n,
          (∀ v, Tendsto (fun N : ℤ =>
            (basis _).coord v (nativeUVCalibratedTransferInsertion D g w₁ L N n))
            atTop (𝓝 ((basis _).coord v (A n 0).1))) ∧
          (∀ v, Tendsto (fun N : ℤ =>
            (basis _).coord v (nativeUVCalibratedTransferInsertion D g w₂ L N (-n)))
            atTop (𝓝 ((basis _).coord v (A n 0).2.1))) ∧
          (∀ v, Tendsto (fun N : ℤ =>
            let mode := nativeUVJointDensityMode D g L N w₁ w₂ n (-n)
            (basis _).coord v (mode - algebraMap ℂ _ (scalarPart mode)))
            atTop (𝓝 ((basis _).coord v (H n)))) ∧
          (A n 0).2.2 = (u w₁ * u w₂) • H n := by
  obtain ⟨_, _, hSingles⟩ := selectedNativeUVTransfer_fullWords_mass_and_limit P
  obtain ⟨d, _, hd, _, hSingles⟩ := hSingles 1 le_rfl
  obtain ⟨e, he, hJoint⟩ := selectedWardUV_oppositeTransfer_jointCutoffLimit P
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro i D c g hg w₁ w₂
  have hg₁ := ball_subset_ball (min_le_left d e) hg
  have hg₂ := ball_subset_ball (min_le_right d e) hg
  filter_upwards [hSingles i, hJoint i g hg₂ w₁ w₂, eventually_gt_atTop (0 : ℝ)] with L hS hJ hL
  intro a A u
  have hT : 0 < c / 2 * L := mul_pos (half_pos (packet7InitialRadius_pos D)) hL
  let _ : Fact (0 < c / 2 * L) := ⟨hT⟩
  let _ : Fact (0 < (1 : ℝ) * (c / 2 * L)) := ⟨by simpa only [one_mul] using hT⟩
  obtain ⟨_, X, _, _, hZero, hX⟩ := hS hL g hg₁ w₁
  obtain ⟨_, Y, _, _, _, hY⟩ := hS hL g hg₁ w₂
  obtain ⟨H, hH⟩ := hJ
  have hSeed (n : ℤ × ℤ) : (A n 0).1 = X n ∧ (A n 0).2.1 = Y (-n) :=
    wardAbsorbedMarks_singletons_eq_calibratedTransferSeeds D g hL w₁ w₂ n (-n)
      (X n) (Y (-n)) (fun v => (hX n v).1) (fun v => (hY (-n) v).1)
  refine ⟨(hSeed 0).1.trans hZero, fun n => H (-n), fun n => ?_⟩
  obtain ⟨hLeft, hRight⟩ := hSeed n
  obtain ⟨_, _, hCoord, hMixed⟩ := hH (-n)
  refine ⟨fun v => ?_, fun v => ?_, ?_, ?_⟩
  · rw [hLeft]
    exact (hX n v).1
  · rw [hRight]
    exact (hY (-n) v).1
  · simpa only [neg_neg] using hCoord
  · simpa only [neg_neg, A, a, u] using hMixed

end TiltedIsing.Impl.Reference.Packet7R1
