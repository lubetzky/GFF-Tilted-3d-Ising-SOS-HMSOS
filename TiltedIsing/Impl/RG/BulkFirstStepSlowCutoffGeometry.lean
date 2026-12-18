-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSlowReconstruction
import Mathlib.Tactic

/-! # A small chart regime for actual slow reconstruction

Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. A positive margin from
the boundary of the Brillouin square is available at every liquid slope.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The liquid zeros lie strictly inside the Brillouin square, in the
product norm used by the external cutoff. -/
theorem firstBulkLiquidRoot_norm_lt_pi (w : LiquidHoneycombWeights) :
    ‖liquidRootPlus w‖ < Real.pi ∧ ‖liquidRootMinus w‖ < Real.pi := by
  have h := liquidRootAngles_mem_Ioo w
  simp only [liquidRootPlus,liquidRootMinus,Prod.norm_def,Real.norm_eq_abs,
    abs_neg,abs_of_pos h.1.1,abs_of_pos h.2.1,max_lt_iff]
  exact ⟨⟨h.1.2,h.2.2⟩,⟨h.1.2,h.2.2⟩⟩

/-- Outside the central square, the extended external symbol is zero
provided its support balls fit strictly inside that square. -/
theorem firstBulkExternalSymbol_unitChart_zero (w : LiquidHoneycombWeights)
    (ζ : FirstParametersProfile) (r : ℝ) (hr : 0 < r)
    (hmargin : 2*r + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (q : Fin 2 → ℝ) (hq : ∃ i, 1/2 ≤ |q i|) :
    infraredUnitChart (firstIntegrationExternalCutoffSymbol w ζ.toFun r) q = 0 := by
  let k : ℝ × ℝ := (2*Real.pi*q 0,2*Real.pi*q 1)
  have hk : Real.pi ≤ ‖k‖ := by
    obtain ⟨i,hi⟩ := hq
    have hi' : i = 0 ∨ i = 1 := by omega
    have habs : Real.pi ≤ |2*Real.pi*q i| := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
      nlinarith [Real.pi_pos]
    rcases hi' with rfl | rfl
    · exact habs.trans (by simpa [k,Prod.norm_def,Real.norm_eq_abs] using
        (le_max_left |2*Real.pi*q 0| |2*Real.pi*q 1|))
    · exact habs.trans (by simpa [k,Prod.norm_def,Real.norm_eq_abs] using
        (le_max_right |2*Real.pi*q 0| |2*Real.pi*q 1|))
  have hdist (p : ℝ × ℝ) (hp : ‖p‖ ≤ max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖) :
      2*r < ‖k-p‖ := by
    have ht : ‖k‖ ≤ ‖k-p‖+‖p‖ := by
      calc
        ‖k‖ = ‖(k-p)+p‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hp := (firstIntegrationExternalChart_plateau ζ.plateau ζ.support r hr
    (liquidRootPlus w) k).2 (hdist _ (le_max_left _ _))
  have hm := (firstIntegrationExternalChart_plateau ζ.plateau ζ.support r hr
    (liquidRootMinus w) k).2 (hdist _ (le_max_right _ _))
  change firstIntegrationRescaledSymbol ζ.toFun r 0 (liquidRootPlus w) k +
    firstIntegrationRescaledSymbol ζ.toFun r 0 (liquidRootMinus w) k = 0
  rw [hp,hm,add_zero]

/-- A nonempty range of cutoff radii satisfies all reconstruction
geometry constraints at every liquid slope. -/
theorem firstBulkSlowReconstruction_radius (w : LiquidHoneycombWeights) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
      2*d ≤ 1 ∧
      6*d < ‖liquidRootPlus w-liquidRootMinus w‖ ∧
      4*d+max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi := by
  have hroot := firstBulkLiquidRoot_norm_lt_pi w
  have hnorm : 0 < ‖liquidRootPlus w-liquidRootMinus w‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have h := congrArg Prod.fst he
    have ha := (liquidRootAngles_mem_Ioo w).1.1
    simp only [liquidRootPlus,liquidRootMinus] at h
    linarith
  let ε := min (1/4 : ℝ) (min
    (‖liquidRootPlus w-liquidRootMinus w‖/12)
    ((Real.pi-max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖)/8))
  have hm : max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi := max_lt hroot.1 hroot.2
  refine ⟨ε,lt_min (by norm_num) (lt_min (by positivity) (by positivity)),?_⟩
  intro d hd hdε
  have h₁ : d ≤ 1/4 := hdε.trans (min_le_left _ _)
  have h₂ : d ≤ ‖liquidRootPlus w-liquidRootMinus w‖/12 :=
    hdε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : d ≤ (Real.pi-max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖)/8 :=
    hdε.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Actual lattice reproduction, now with the chart-boundary condition
proved from the small-radius geometry rather than assumed. -/
theorem firstBulkExternalKernel_reproduces_slow_of_smallRadius
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (x : ℤ × ℤ) :
    HasSum (fun z => firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z *
      firstIntegrationSlowKernel D (x-z)) (firstIntegrationSlowKernel D x) := by
  apply firstBulkExternalKernel_reproduces_slow D ζ hd hsep
  apply firstBulkExternalSymbol_unitChart_zero D.weights ζ _ (mul_pos (by norm_num) D.d.2)
  linarith

end TiltedIsing.Impl.RG
