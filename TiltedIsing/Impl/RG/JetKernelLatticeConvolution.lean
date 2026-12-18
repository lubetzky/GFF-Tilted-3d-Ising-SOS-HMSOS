-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowConvolution
public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import Mathlib.Tactic

/-!
# Absolute lattice convolution and its Fourier series

 Both freely summed lattice positions are retained
until absolute convergence justifies their interchange. The character
is the same angular character used by the jet kernel carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The continuous Fourier series of a summable lattice function,
with the negative phase matching the inverse-transform convention. -/
@[expose] noncomputable def jetLatticeFourier (A : ℤ × ℤ → ℂ) (q : ℝ × ℝ) : ℂ :=
  ∑' x : ℤ × ℤ, A x * renormalizedLatticeCharacter (-q) x

/-- Relative and absolute convolution positions are equivalent. -/
@[expose] def jetConvolutionPositionEquiv :
    ((ℤ × ℤ) × (ℤ × ℤ)) ≃ ((ℤ × ℤ) × (ℤ × ℤ)) where
  toFun zy := (zy.1 + zy.2, zy.2)
  invFun ay := (ay.1 - ay.2, ay.2)
  left_inv zy := by ext <;> simp
  right_inv ay := by ext <;> simp

/-- Absolute convergence of the full convolution with its Fourier
phase, derived from the two input L1 masses. -/
theorem jetLatticeConvolution_summable
    (A B : ℤ × ℤ → ℂ) (hA : Summable (fun x => ‖A x‖))
    (hB : Summable (fun x => ‖B x‖)) (q : ℝ × ℝ) :
    Summable (fun ay : (ℤ × ℤ) × (ℤ × ℤ) =>
      ‖B (ay.1 - ay.2) * A ay.2 * renormalizedLatticeCharacter (-q) ay.1‖) := by
  have hh : Summable (fun zy : (ℤ × ℤ) × (ℤ × ℤ) => ‖B zy.1‖ * ‖A zy.2‖) :=
    hB.mul_of_nonneg hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply jetConvolutionPositionEquiv.summable_iff.mp
  convert hh using 1
  funext zy
  simp [jetConvolutionPositionEquiv, norm_mul]

/-- Fourier series turn an absolutely summable lattice convolution
into the product of the two Fourier series. -/
theorem jetLatticeFourier_convolution
    (A B : ℤ × ℤ → ℂ) (hA : Summable (fun x => ‖A x‖))
    (hB : Summable (fun x => ‖B x‖)) (q : ℝ × ℝ) :
    jetLatticeFourier (fun a => ∑' y : ℤ × ℤ, B (a - y) * A y) q =
      jetLatticeFourier B q * jetLatticeFourier A q := by
  have hs := (jetLatticeConvolution_summable A B hA hB q).of_norm
  unfold jetLatticeFourier
  conv_lhs =>
    enter [1, x]
    rw [← tsum_mul_right]
  rw [← hs.tsum_comm]
  have he (y : ℤ × ℤ) :
      (∑' a : ℤ × ℤ, B (a - y) * A y * renormalizedLatticeCharacter (-q) a) =
        (∑' z : ℤ × ℤ, B z * renormalizedLatticeCharacter (-q) z) *
          (A y * renormalizedLatticeCharacter (-q) y) := by
    rw [← (Equiv.addRight y).tsum_eq
      (fun a : ℤ × ℤ => B (a - y) * A y * renormalizedLatticeCharacter (-q) a)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right, jetLatticeCharacter_add]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro z
    ring
  simp_rw [he]
  rw [tsum_mul_left]

end TiltedIsing.Impl.RG
