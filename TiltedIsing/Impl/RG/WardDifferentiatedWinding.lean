-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledTorusDomination
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters

/-- On the short part of the placed history, the signed torus-minus-plane
line consists of the nonprincipal images. The quantitative bound holds
for all contracted derivative orders and through the volume horizon. -/
theorem selectedWardDifferentiatedLine_winding_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L → ∀ (u v : ℕ), u+v ≤ 4 →
        ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖x‖ ≤ L/4 →
          ‖absorbedTorusShellCoordinate Q c L j (nativeStepRatio D g j) w u v x -
            shellMultiPartial (shellInverseFourierInterpolation
              (Q.shellMultiplier c j (nativeStepRatio D g j) w)) (u,v) x‖ ≤
            C * R^(1+(u+v)) * Real.exp (-a * Real.sqrt (R*L)) := by
  obtain ⟨M, δ, hM, hδ, hDom⟩ := selectedOrdinary_torusCoordinate_domination P
  obtain ⟨K, a, hK, ha, hTail⟩ := referenceTorus_image_tail_bound (E := ℝ × ℝ)
    δ (1/2) 1 hδ (by norm_num) zero_lt_one
  refine ⟨K*M, a, mul_pos hK hM, ha, ?_⟩
  intro i g j D Q c R hz L hrL u v huv w x hx
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let G := shellMultiPartial (shellInverseFourierInterpolation
    (Q.shellMultiplier c j (nativeStepRatio D g j) w)) (u,v)
  let p (n : ℤ × ℤ) : ℝ × ℝ := -(L * (n.1 : ℝ), L * (n.2 : ℝ))
  let F (n : ℤ × ℤ) := imageSign n * G (x+p n)
  have hP (n : ℤ × ℤ) : (1/2 : ℝ)*L*momentumNorm (n.1,n.2) ≤ ‖p n‖ := by
    simpa only [p, norm_neg] using squarePeriod_spacing L hL.le n
  have hx' : ‖x‖ ≤ (1/2 : ℝ)*L/2 := by linarith
  have hrL' : 1 ≤ L*R := by rwa [mul_comm]
  have hPlanar := (hDom i j (nativeStepRatio D g j) hz w u v huv).1
  obtain ⟨hSumm, hDiff⟩ := hTail p L R (M * R^(1+(u+v))) hL hR (by positivity) hrL'
    hP x hx' imageSign G norm_imageSign hPlanar
  have h0 : F 0 = G x := by
    have hSign : imageSign (0 : ℤ × ℤ) = 1 := by simp [imageSign]
    have hp : p 0 = 0 := by simp [p, show ((0, 0) : ℝ × ℝ) = 0 from rfl]
    simp only [F, hp, hSign, add_zero, one_mul]
  rw [absorbedTorusShellCoordinate_eq_imageSeries Q (packet7Radius_pos D) j hz w u v hL x]
  simp only [sub_eq_add_neg] at ⊢
  change ‖(∑' n, F n) - G x‖ ≤ _
  rw [← h0, imageSeries_sub_zero_eq F hSumm]
  exact hDiff.trans_eq (by ring)

end TiltedIsing.Impl.RG.Weak51.WardMerger
