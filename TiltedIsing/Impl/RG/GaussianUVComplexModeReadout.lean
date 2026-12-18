-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVModeConservation
import all TiltedIsing.Impl.RG.GaussianUVModeConservation
import Mathlib.Tactic

/-! # Conserved ultraviolet modes for complex Fourier tests -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

/-- For a labelled pair the signed mixed coefficient keeps the complex
product of the two Fourier probes at opposite transfers. -/
theorem packet8UV_finiteReadout_complex (D : AdaptedInfraredCutoffData) (g : ℝ)
    {L : ℝ} (hL : 0 < L) (N : ℤ) (a b : Bool) (J₁ J₂ : Profile) :
    finite D g (labels a b J₁ J₂) L N =
      calibration D g a b / (L : ℂ)^2 *
        ∑ q ∈ packet8UVBox L N,
          (packet8ProfileFourier J₁ (-(packet8UVTransfer D L q)) *
            packet8ProfileFourier J₂ (packet8UVTransfer D L q)) *
          packet8UVTwoDensity D (g : ℂ) L N (packet8ChiralitySign a)
            (packet8ChiralitySign b) q := by
  classical
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [modesUV D g hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hneg : -q ∈ packet8UVBox L N := by
    simp only [packet8UVBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg,
      Prod.snd_neg] at hq ⊢
    omega
  rw [Finset.sum_eq_single_of_mem (-q) hneg]
  · simp only [neg_add_cancel, ite_true, negTransferUV]
    unfold calibration
    exact factorUV _ _ _ _ _ _ hL'
  · intro p _ hp
    rw [ite_eq_right (mt eq_neg_of_add_eq_zero_left hp)]
    simp

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
