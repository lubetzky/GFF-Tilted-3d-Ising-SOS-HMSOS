-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedGerms
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TiltedIsing.External.Defs.GMT17PrintedHorizontal
public import TiltedIsing.External.Defs.GMT17PrintedJets
import Mathlib.Tactic

/-! # The two conserving readouts of the printed action -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Topology

theorem horizontal_zero : horizontal 0 = 0 := rfl

theorem continuous_horizontal : Continuous horizontal :=
  continuous_pi fun _ => continuous_id.prodMk continuous_const

/-- The scalar readouts are independent of the chosen germs. -/
theorem Jets.unique {j : ℕ} {V : Action j} {ell z ell' z' : ℝ}
    (h : Jets j V ell z) (h' : Jets j V ell' z') : ell = ell' ∧ z = z' := by
  obtain ⟨F, G, hF, hG, hval, hd⟩ := h
  obtain ⟨F', G', hF', hG', hval', hd'⟩ := h'
  refine ⟨Complex.ofReal_injective (hval.symm.trans
    ((hF.eventuallyEq hF').eq_of_nhds.trans hval')), ?_⟩
  have hT : Filter.Tendsto horizontal (𝓝 0) (𝓝 0) := by
    simpa only [← horizontal_zero] using (continuous_horizontal.continuousAt (x := 0)).tendsto
  have hEq : (fun t => (2 : ℂ)⁻¹ * G (horizontal t)) =ᶠ[𝓝 0]
      fun t => (2 : ℂ)⁻¹ * G' (horizontal t) :=
    (hT.eventually (hG.eventuallyEq hG')).mono fun _ ht => congrArg _ ht
  exact Complex.ofReal_injective
    (mul_left_cancel₀ Complex.I_ne_zero ((hd.congr_of_eventuallyEq hEq.symm).unique hd'))

/-- The vanishing tested action has zero jets at each scale. -/
theorem jets_zero (j : ℕ) : Jets j (fun _ _ => 0) 0 0 := by
  have hz {n : ℕ} (color : Fin (n + 1) → Fin 4) :
      HasConservingGerm (j := j) (fun _ => 0) color (fun _ => 0) := by
    refine ⟨1, one_pos, continuousOn_const, fun q _ _ => ?_⟩
    simp [conservingPairing]
  refine ⟨fun _ => 0, fun _ => 0, hz id, hz _, by simp, ?_⟩
  simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))

end TiltedIsing.Impl.Reference.GMT17Printed
