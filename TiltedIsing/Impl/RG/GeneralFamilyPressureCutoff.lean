-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingQuantitativeCutoff
import Mathlib.Tactic

/-! # Identification of the compact pressure cutoff at a prescribed radius -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Transfer

/-- The weight-dependent part of the quantitative torus cutoff family. -/
@[expose] noncomputable def generalFamilyPressureCutoff
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (w : LiquidHoneycombWeights) :
    TorusFirstStepCutoff :=
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  witnessFirstStepPressureCutoff c d exterior.choose hc hd exterior.choose_spec.choose_spec.1 w

/-- The compact pressure and geometry caps leave a sufficiently small
prescribed exterior radius unchanged. -/
theorem generalFamilyPressureCutoff_eq_capped_of_smallRadius
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ cap > 0, ∀ (w : K) (d : ℝ) (hd : 0 < d), d ≤ cap →
      let cut := generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights
      cut = witnessFirstStepCappedCutoff w.val.toLiquidHoneycombWeights d hd ∧
        cut.cutoff.d.val = d := by
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  let M := exterior.choose
  obtain ⟨g,hg,hgeometry⟩ := witnessFirstStep_sourceCutoffRadius_lower_uniform K hK
  obtain ⟨p,hp,hpressure⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  let A := 32 * ((c * Real.exp 1) * (3 * Real.exp 1 * M) + 1)
  have hA : 0 < A := by dsimp [A]; positivity [exterior.choose_spec.choose_spec.1]
  refine ⟨min g ((p/A)^2), lt_min hg (pow_pos (div_pos hp hA) _), ?_⟩
  intro w d hd hdCap
  have hg' : d ≤ torusFirstStepSourceCutoffRadius w.val.toLiquidHoneycombWeights :=
    (hdCap.trans (min_le_left _ _)).trans (hgeometry w.val w.property)
  have hp' : d ≤ (freeDimerPressure w.val.toLiquidHoneycombWeights / A)^2 :=
    (hdCap.trans (min_le_right _ _)).trans (pow_le_pow_left₀ (div_nonneg hp.le hA.le)
      (div_le_div_of_nonneg_right (hpressure w.val w.property) hA.le) _)
  have heq : generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights =
      witnessFirstStepCappedCutoff w.val.toLiquidHoneycombWeights d hd := by
    unfold generalFamilyPressureCutoff witnessFirstStepPressureCutoff
    change witnessFirstStepCappedCutoff _ (min d
      ((freeDimerPressure w.val.toLiquidHoneycombWeights / A)^2)) _ = _
    simp only [min_eq_left hp']
  have hradius := (witnessFirstStepCappedCutoff_spec w.val.toLiquidHoneycombWeights d hd).2.2
  rw [min_eq_right hg'] at hradius
  exact ⟨heq, heq ▸ hradius⟩

/-- At a sufficiently small prescribed radius, the quantitative torus
selector uses the actual static first-parameters cutoff (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). The cap is uniform over the whole compact weight set. -/
theorem generalFamilyPressureCutoff_eq_static_of_smallRadius
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ cap > 0, ∀ (w : K) (d : ℝ) (hd : 0 < d), d ≤ cap →
      ∀ hangle : d ≤ liquidRootAngle₁ w.val.toLiquidHoneycombWeights / 4,
        (generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights).cutoff =
          firstParametersCutoff w.val.toLiquidHoneycombWeights d hd hangle := by
  obtain ⟨cap,hcap,hsmall⟩ := generalFamilyPressureCutoff_eq_capped_of_smallRadius K hK c hc
  refine ⟨cap,hcap,?_⟩
  intro w d hd hdCap hangle
  obtain ⟨heq,hradius⟩ := hsmall w d hd hdCap
  rw [heq] at hradius ⊢
  let v := w.val.toLiquidHoneycombWeights
  let mk (r : {r : ℝ // 0 < r ∧ r ≤ liquidRootAngle₁ v / 4}) :=
    firstParametersCutoff v r.val r.property.1 r.property.2
  have hcapped : (witnessFirstStepCappedCutoff v d hd).cutoff.d.val ≤ liquidRootAngle₁ v / 4 :=
    hradius.trans_le hangle
  have h := congrArg mk (Subtype.ext hradius :
    (⟨(witnessFirstStepCappedCutoff v d hd).cutoff.d.val,
      (witnessFirstStepCappedCutoff v d hd).cutoff.d.property, hcapped⟩ :
        {r : ℝ // 0 < r ∧ r ≤ liquidRootAngle₁ v / 4}) = ⟨d, hd, hangle⟩)
  exact h

end TiltedIsing.Impl.RG.Weak51

