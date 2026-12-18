-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import all TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes

/-! # Incoming cutoff bounds for a nonzero routed shell product -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Each leg of a nonvanishing routed shell product is in the incoming
Fourier band. The retained momenta are assumed to be in the next shell's
band, and Wick partners carry the same shell momentum. -/
theorem packet9RouteB_routedWord_incomingBand
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {q n : ℕ}
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (t : Fin q → ℝ × ℝ)
    (u : Fin n → ℝ × ℝ)
    (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (ht : (∏ l, criticalComplexShells D z true j (w l) (t l)) ≠ 0) :
    ∀ l, momentumNorm (D.A
      (Fin.append (Fin.append (t ∘ σ.symm) t) u l)) < 2 * infraredScale D.shell j := by
  have hLine (l : Fin q) : momentumNorm (D.A (t l)) < 2 * infraredScale D.shell j := by
    apply momentumNorm_lt_of_adaptedCutoff_ne_zero
    intro h
    apply ht
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    exact jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero D j (w l) _ _ _ true (t l) h
  have hRetained (l : Fin n) : momentumNorm (D.A (u l)) < 2 * infraredScale D.shell j := by
    have h := hu l
    have hR : 0 < infraredScale D.shell j := by
      unfold infraredScale
      positivity [D.shell.dStar.property]
    rw [infraredScale_succ] at h
    linarith
  intro l
  refine Fin.addCases ?_ (fun i => by simpa only [Fin.append_right] using hRetained i) l
  intro l
  rw [Fin.append_left]
  refine Fin.addCases ?_ (fun i => by simpa only [Fin.append_right] using hLine i) l
  intro i
  simpa only [Fin.append_left, Function.comp_apply] using hLine (σ.symm i)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
