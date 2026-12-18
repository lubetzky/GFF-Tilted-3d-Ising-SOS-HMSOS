-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepCutoffNonvacuity
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import Mathlib.Tactic

/-! # Compact-weight geometry of the first-step cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers RG

private theorem continuous_normalizedLiquidAngles :
    Continuous normalizedLiquidAngle₁ ∧ Continuous normalizedLiquidAngle₂ := by
  have ha : Continuous (fun w : NormalizedLiquidWeight => w.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hb : Continuous (fun w : NormalizedLiquidWeight => w.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hc : Continuous (fun w : NormalizedLiquidWeight => w.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  constructor
  · unfold normalizedLiquidAngle₁
    exact Real.continuous_arccos.comp ((((hc.pow 2).sub (ha.pow 2)).sub (hb.pow 2)).div
      ((continuous_const.mul ha).mul hb) fun w =>
        mul_ne_zero (mul_ne_zero two_ne_zero w.2.1.ne') w.2.2.1.ne')
  · unfold normalizedLiquidAngle₂
    exact Real.continuous_arccos.comp ((((hb.pow 2).sub (ha.pow 2)).sub (hc.pow 2)).div
      ((continuous_const.mul ha).mul hc) fun w =>
        mul_ne_zero (mul_ne_zero two_ne_zero w.2.1.ne') w.2.2.2.1.ne')

/-- The geometric radius cap from the source first-step construction has
a strictly positive lower bound on each compact liquid weight set.
Both the Fermi-ball separation and Brillouin-boundary provisions are
included in the cap (Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]). -/
theorem witnessFirstStep_sourceCutoffRadius_lower_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) :
    ∃ d₀ > 0, ∀ w ∈ K, d₀ ≤ torusFirstStepSourceCutoffRadius w.toLiquidHoneycombWeights := by
  obtain ⟨h₁, h₂⟩ := continuous_normalizedLiquidAngles
  have hcap : Continuous (fun w : NormalizedLiquidWeight =>
      torusFirstStepSourceCutoffRadius w.toLiquidHoneycombWeights) := by
    change Continuous (fun w : NormalizedLiquidWeight => min
      (min (normalizedLiquidAngle₁ w / 8)
        (((Real.pi - max (normalizedLiquidAngle₁ w) (normalizedLiquidAngle₂ w)) / 2) / 4)) (1/2))
    exact ((h₁.div_const 8).min
      (((continuous_const.sub (h₁.max h₂)).div_const 2).div_const 4)).min continuous_const
  apply hK.exists_forall_le' hcap.continuousOn
  intro w hw
  have ha := (liquidRootAngles_mem_Ioo w.toLiquidHoneycombWeights).1.1
  have hb := firstIntegrationBoundaryScale_pos w.toLiquidHoneycombWeights
  unfold torusFirstStepSourceCutoffRadius
  exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)

/-- First-step profile cutoff with a prescribed positive analytic cap.
The radius is the smaller of that cap and the geometric radius. -/
@[expose] noncomputable def witnessFirstStepCappedCutoff
    (w : LiquidHoneycombWeights) (cap : ℝ) (hcap : 0 < cap) : TorusFirstStepCutoff := by
  let d := min (torusFirstStepSourceCutoffRadius w) cap
  have ha := (liquidRootAngles_mem_Ioo w).1.1
  have hb := firstIntegrationBoundaryScale_pos w
  have hd : 0 < d := lt_min (lt_min (lt_min (by positivity) (by positivity)) (by norm_num)) hcap
  have hgeom : d ≤ torusFirstStepSourceCutoffRadius w := min_le_left _ _
  have hangle : d ≤ liquidRootAngle₁ w / 4 := by
    apply hgeom.trans
    unfold torusFirstStepSourceCutoffRadius
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  have hbound : d ≤ firstIntegrationBoundaryScale w / 4 :=
    hgeom.trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨firstParametersCutoff w d hd hangle, firstParametersProfile,
    firstParametersCutoff_usesProfile w d hd hangle, ?_, ?_, hgeom.trans (min_le_right _ _)⟩
  · change d < firstIntegrationBoundaryScale w
    linarith
  · change 2*d < firstIntegrationBoundaryScale w
    linarith

/-- The capped cutoff uses the original weights and profile. Its actual radius
is the minimum of the geometric and analytic caps. -/
theorem witnessFirstStepCappedCutoff_spec
    (w : LiquidHoneycombWeights) (cap : ℝ) (hcap : 0 < cap) :
    let D := witnessFirstStepCappedCutoff w cap hcap
    D.cutoff.weights = w ∧ D.profile = firstParametersProfile ∧
      D.cutoff.d.1 = min (torusFirstStepSourceCutoffRadius w) cap :=
  ⟨rfl, rfl, rfl⟩

/-- A common geometric cap and any common positive analytic cap leave a
positive lower radius for the actual cutoff on the whole compact set. -/
theorem witnessFirstStepCappedCutoff_lower_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (cap : ℝ) (hcap : 0 < cap) :
    ∃ d₀ > 0, ∀ w ∈ K,
      d₀ ≤ (witnessFirstStepCappedCutoff w.toLiquidHoneycombWeights cap hcap).cutoff.d.1 := by
  obtain ⟨d, hd, hgeo⟩ := witnessFirstStep_sourceCutoffRadius_lower_uniform K hK
  refine ⟨min d cap, lt_min hd hcap, fun w hw => ?_⟩
  rw [(witnessFirstStepCappedCutoff_spec _ cap hcap).2.2]
  exact min_le_min (hgeo w hw) le_rfl

end TiltedIsing.Impl.Transfer
