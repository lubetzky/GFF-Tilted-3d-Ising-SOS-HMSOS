-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepCutoffGeometry
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynData
import Mathlib.Tactic

/-! # The exterior radius of the matched witness first step -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG

/-- At a fixed liquid weight the same positive radius balances the spatial fields and provides
the exterior multiplier of the moving first step. It can be chosen arbitrarily small by
shrinking the allowed (s_0) before fixing the matched parameters (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem witnessMovingExterior (w : LiquidHoneycombWeights) (dmax : ℝ) (hdmax : 0 < dmax) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ cut : TorusFirstStepCutoff,
        cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧
        cut.cutoff.d.1 = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w) * s.1 ∧
        cut.cutoff.d.1 ≤ dmax ∧
        (∀ z k, physicalDispersionCutoff
          (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) z) k ≠ 0 →
          firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
            (2 * cut.cutoff.d.1) k = 1) := by
  let S := kasteleynDressedDispersionSource w
  let A := firstStepFamilyMovingSupportConstant S
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos S
  have hgeo : 0 < torusFirstStepSourceCutoffRadius w := by
    have ha := (liquidRootAngles_mem_Ioo w).1.1
    have hb := firstIntegrationBoundaryScale_pos w
    unfold torusFirstStepSourceCutoffRadius
    exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hsep := firstStepFamily_liquidRoot_distance_pos w
  let cap := min (min (torusFirstStepSourceCutoffRadius w) dmax)
    (‖liquidRootPlus w - liquidRootMinus w‖ / 12)
  have hcap : 0 < cap := lt_min (lt_min hgeo hdmax) (by positivity)
  refine ⟨min (dressedSourceFastScale S) (cap / A),
    lt_min (dressedSourceFastScale_spec S).1 (div_pos hcap hA), ?_⟩
  intro s hs b hb hbε
  have hs' : s.1 ≤ dressedSourceFastScale S := hs.trans (min_le_left _ _)
  have hb' : b ≤ dressedSourceFastScale S := hbε.trans (min_le_left _ _)
  let F := kasteleynMovingFastFamily w s b hb hs' hb'
  let d := A * s.1
  have hd : 0 < d := mul_pos hA s.property
  have hsmall : d ≤ cap := by
    rw [show d = s.1 * A by dsimp [d]; ring]
    exact (le_div_iff₀ hA).mp (hs.trans (min_le_right _ _))
  let cut := witnessFirstStepCappedCutoff w d hd
  obtain ⟨hw, hprofile, hr⟩ := witnessFirstStepCappedCutoff_spec w d hd
  change cut.cutoff.d.1 = _ at hr
  rw [min_eq_right ((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _))] at hr
  refine ⟨hs', hb', cut, hw, hprofile, hr, hr.le.trans ((hsmall.trans (min_le_left _ _)).trans
    (min_le_right _ _)), ?_⟩
  intro z k hk
  obtain ⟨t, m, n, ht, hball⟩ := firstStepFamilyMoving_support_lift F z k hk
  have hball' : ‖t-liquidRootPlus w‖ ≤ d ∨ ‖t-liquidRootMinus w‖ ≤ d := by
    change ‖t - Complex.equivRealProd ((kasteleynFamilyChart w).p 0)‖ ≤ d ∨
      ‖t - Complex.equivRealProd ((kasteleynFamilyChart w).p 1)‖ ≤ d at hball
    simpa [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd] using hball
  have hbound := cut.externalSupportInsideFourierBoundary
  rw [hw, hr] at hbound
  have hdist : d ≤ ‖liquidRootPlus w - liquidRootMinus w‖ / 12 :=
    hsmall.trans (min_le_right _ _)
  rw [hw, hprofile, hr, ht]
  exact firstStepFamilyPeriodicExternal_one_of_lift w firstParametersProfile.support
    firstParametersProfile.plateau (by positivity) hbound (by linarith) t m n
    (hball'.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith)))

end TiltedIsing.Impl.Transfer
end
