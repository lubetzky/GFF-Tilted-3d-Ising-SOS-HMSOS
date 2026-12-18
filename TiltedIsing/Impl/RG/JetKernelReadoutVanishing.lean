-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbolJets
public import TiltedIsing.Impl.RG.JetKernelMoments
import Mathlib.Tactic

/-!
# The local readout vanishes on irrelevant kernels
 This concerns the actual
symbol-jet readout. In particular its slope components are derivatives
of convergent Fourier series, rather than coefficients assigned by a
support predicate. The positive stretched-weight parameter supplies
all required first spatial moments.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Every finite jet kernel has a differentiable symbol along each
real momentum direction, including the full derivative-label sum. -/
theorem JetKernel.FiniteAt.symbolLine_differentiableAt_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => K.symbol (n + 1) α (fun i => t • q i)) 0 :=
  (K.symbolLine_hasDerivAt_zero (n + 1) α q
    (fun m => hK.pinned_summable hκ.le hρ hs n (fun i => (α i, m i)))
    (fun m => hK.fourier_moment_summable hκ hρ hs n (fun i => (α i, m i)) q)).differentiableAt

/-- Every component of L is zero on the irrelevant
carrier. Finiteness and positive weight/scale parameters are exactly
the analytic domain of the jet-kernel norm. The readout scale t is
arbitrary, since the constant coefficient is already zero. -/
theorem JetKernel.IsIrrelevant.localReadout_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hI : K.IsIrrelevant) (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (t : ℝ) :
    K.localReadout t = ⟨0, 0, 0⟩ := by
  have hd (w a : Fin 2) :
      deriv (fun u : ℝ => K.symbol 1 (jetQuadraticLabels w)
        (fun _ => u • jetMomentumBasis a)) 0 = 0 :=
    (hI.quadratic_symbolLine_hasDerivAt_zero (jetQuadraticLabels w)
      (fun _ => jetMomentumBasis a)
      (fun m => hK.pinned_summable hκ.le hρ hs 0
        (fun i => (jetQuadraticLabels w i, m i)))
      (fun m => hK.fourier_moment_summable hκ hρ hs 0
        (fun i => (jetQuadraticLabels w i, m i)) (fun _ => jetMomentumBasis a))).deriv
  unfold JetKernel.localReadout
  congr 1
  · funext w
    simp only [hI.quadratic_symbol_zero, zero_div, Pi.zero_apply]
  · funext w a
    exact hd w a
  · exact hI.quartic_symbol_zero id

end TiltedIsing.Impl.RG
