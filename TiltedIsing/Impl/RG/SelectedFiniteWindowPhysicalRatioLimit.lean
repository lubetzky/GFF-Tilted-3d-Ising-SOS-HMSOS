-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalSeedLimit

/-! # Cutoff convergence of the scalar jet on the physical UV window -/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Removing the UV cutoff at fixed physical period carries the signed
four-mode scalar readout of the finite seed to the same readout of the
native restart. -/
theorem finiteWindow_physicalSeedRatio_tendsto_nativeRestart
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ packet7InitialRadius D / 2 * L →
      ∀ (g : ℝ), ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      (∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
        n ∈ irModes (packet7InitialRadius D) L) →
      let c := packet7InitialRadius D
      let P := packet7C3Parameters D
      Tendsto (fun N : ℕ => P.scalarRatio (finiteLocalValues c L (ordinary ⟨D,L,hL,N⟩ g 0 L)))
        atTop (𝓝 (P.scalarRatio (finiteLocalValues c L
          (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian (g : ℂ) L)))) := by
  obtain ⟨γ, hγ, hPair⟩ := finiteWindow_ordinaryPair_tendsto_nativeRestart K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth L hL hSide g hg hmode c P
  let V (N : ℕ) := ordinary ⟨D,L,hL,N⟩ g 0 L
  let U := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian (g : ℂ) L
  have h (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
      Tendsto (fun N : ℕ => twoPointKernel c L (V N) n 1) atTop
        (𝓝 (twoPointKernel c L U n 1)) := by
    have hp := hPair D hWidth L hL hSide g hg n hn
    change Tendsto (fun N : ℕ => twoPointKernel c L (V N) n 1) atTop
      (𝓝 (twoPointKernel c L U n 1))
    simp only [twoPointKernel, dif_pos hn, pairCoeff]
    exact hp.neg.const_mul ((L : ℂ)^2)
  have h₀ := h (0,0) (hmode _ (by simp))
  have h₁ := h (0,-1) (hmode _ (by simp))
  have h₂ := h (-1,0) (hmode _ (by simp))
  have h₃ := h (-1,-1) (hmode _ (by simp))
  exact (((((h₀.sub h₁).add h₂).sub h₃).const_mul ((L : ℂ) / (4 * Real.pi))).neg.div_const
    (P.sqrtDisc : ℂ))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
