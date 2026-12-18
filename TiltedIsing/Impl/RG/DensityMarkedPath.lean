-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPhysicalCarry
public import TiltedIsing.Impl.Reference.Geometric

/-! # Path summation for the signed physical one-source comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Finset Lozenge
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Sum the reserve on the path to a marked difference, then the reserve
on the path to the local source. The majorant includes all four physical
source labels, including the mixed chiralities. -/
theorem packet8_densityDefect_le_of_markedContractionPath
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (g : ℝ) (r : Fin 3) (ω : Fin 2)
    (h : CoefficientRgPhysicalSourceReadoutInputs T.native T.shells T.prescription
      T.compensated T.sourceField (F := {(0, r)}) (fun _ => 1))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hd : 0 ≤ d) :
    let bilinear := fun j a b => sourceRGRawBilinearReadout
      (sourceRGRawOneSource (sourceRGSourceFieldDifference T.native T.shells T.prescription
        T.compensated T.sourceField j) (F := {(0, r)}) (fun _ => 1)) a b
    ∀ (hGrowth : ∀ t, (∑ a : Fin 2 × Fin 2, ‖bilinear t a.1 a.2‖) ≤
      M * ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ t)
    (hCarry : ∀ j, ‖(T.prescription.normalization j)⁻¹ - nativeCarry T.native j g‖ ≤
      B * d * decay (1 / 8) ^ j)
    (hMarked : ∀ j,
      let K := sourceRGRawOneSource
        (sourceRGSourceFieldDifference T.native T.shells T.prescription
          T.compensated T.sourceField j) (F := {(0, r)}) (fun _ => 1)
      let L := sourceRGRawMarkedContraction (sourceRGPairing T.native T.shells j)
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value K
      ‖(T.prescription.normalization j)⁻¹ * sourceRGRawBilinearReadout L ω ω -
        ∑ t ∈ range (j+1), packet8ReferenceMemory T.native g ω j t * T.density t r ω‖ ≤
        B * d * decay (1 / 4) ^ j +
          B * d * (∑ l ∈ range (j+1), decay (1 / 4) ^ (j-l) * decay (1 / 8) ^ l) *
            ∑ t ∈ range (j+1), decay (1 / 4) ^ (j-t) *
              ∑ a : Fin 2 × Fin 2, ‖bilinear t a.1 a.2‖),
    let E := B + B / (1 - decay (1 / 4) / decay (1 / 8))
    ∀ j, ‖packet8DensityDefect T g r ω j‖ ≤
      (E + E * M / (1 - decay (1 / 4))) * d * decay (1 / 16) ^ j := by
  intro bilinear hGrowth hCarry hMarked
  let s := decay (1 / 4)
  let v := decay (1 / 8)
  let c := 1 - s / v
  let E := B + B / c
  let G (t : ℕ) := ∑ a : Fin 2 × Fin 2, ‖bilinear t a.1 a.2‖
  have hs : 0 ≤ s := (decay_pos _).le
  have hv : 0 < v := decay_pos _
  have hsv : s < v := by
    unfold s v decay
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hv).mpr hsv)
  have hDiv : 0 ≤ B / c := div_nonneg hB hc.le
  have hG (t : ℕ) : 0 ≤ G t := sum_nonneg (fun _ _ => norm_nonneg _)
  have hGN (t : ℕ) : ‖(G t : ℂ)‖ = G t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG t)]
  change ∀ j, _ ≤ (E + E * M / (1 - s)) * d * decay (1 / 16) ^ j
  apply packet8_densityDefect_le_of_path_and_growth (Γ := fun t => (G t : ℂ))
    (add_nonneg hB hDiv) hM hd (fun t => (hGN t).trans_le (hGrowth t))
  intro j
  simp_rw [hGN]
  let U := ∑ t ∈ range (j+1), s ^ (j-t) * G t
  have hU : 0 ≤ U := sum_nonneg (fun t _ => mul_nonneg (pow_nonneg hs _) (hG t))
  have hDiag : ‖T.density j r ω‖ ≤ U := by
    have hdiag : ‖T.density j r ω‖ ≤ G j := by
      exact single_le_sum (f := fun a : Fin 2 × Fin 2 => ‖bilinear j a.1 a.2‖)
        (fun _ _ => norm_nonneg _) (mem_univ (ω, ω))
    apply hdiag.trans
    simpa only [Nat.sub_self, pow_zero, one_mul] using
      (single_le_sum (f := fun t => s ^ (j-t) * G t)
        (fun t _ => mul_nonneg (pow_nonneg hs _) (hG t)) (mem_range.mpr j.lt_succ_self))
  have hConvolution := geometric_convolution_le hv hs hsv j
  rw [packet8_densityDefect_eq_carry_and_marked_sub_memory_of_readout T g r ω j h]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ B * d * v ^ j * U + (B * d * s ^ j +
        B * d * (∑ l ∈ range (j+1), s ^ (j-l) * v ^ l) * U) := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul (hCarry j) hDiag (norm_nonneg _) (by positivity)) (hMarked j)
    _ ≤ B * d * v ^ j * U + (B * d * s ^ j + B * d * (v ^ j / c) * U) :=
      add_le_add le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hConvolution (mul_nonneg hB hd)) hU))
    _ = B * d * s ^ j + E * d * v ^ j * U := by unfold E; ring
    _ ≤ E * d * s ^ j + E * d * v ^ j * U :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hDiv) hd) (pow_nonneg hs _)) le_rfl

end TiltedIsing.Impl.RG.Weak51
