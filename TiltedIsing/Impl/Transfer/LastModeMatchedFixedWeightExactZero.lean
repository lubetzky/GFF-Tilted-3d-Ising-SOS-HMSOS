-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMatchedExactZeroSetup
public import TiltedIsing.Impl.Transfer.LastModeMatchedInitialReality
import Mathlib.Tactic

/-! # Readouts in a fixed exact-zero chart at the matched outer scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

/-- One exact-zero witness at the fixed weight and scales serves every selected
moving member of that weight. The physical setup and the fast rows of the same
first-step family agree throughout the parameter domain (Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_fixedWeightExactZero_of_caps
    (w : LiquidHoneycombWeights)
    (W₀ : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b)
    (hs : s.val ≤ dressedDispersionFamilyExactZeroScale (kasteleynDressedDispersionSourceWith w W₀))
    (hbsmall : b ≤ dressedDispersionFamilyExactZeroScale (kasteleynDressedDispersionSourceWith w W₀)) :
    let E : DressedDispersionSourceExactZeroFamily :=
      ⟨kasteleynDressedDispersionSourceWith w W₀, s, b, hb, hs, hbsmall⟩
    E.s₀.val ≤ 1 ∧
    ∀ (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
      (hsFast : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
      (hbFast : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W)),
      let F := kasteleynMovingFastFamilyOf w W s b hb hsFast hbFast
      (∀ z : DressedSourceParameter s.val b, sourceFastSetup F z = E.physicalSetup z) ∧
      ∀ {Cf : FirstStepFamilyConstants}
        (Kf : FirstStepFamilyData (DressedSourceParameter s.val b) Cf),
        (∀ z x, Kf.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
        ∀ z x, Kf.covariance.kernel z x = dressedSourceFastSpatialMatrixElement E.toFast z x := by
  intro E
  have hsFast := hs.trans ((dressedDispersionFamilyExactZeroScale_le_nodeScale E.source).trans
    (dressedDispersionFamilyNodeScale_le_fastScale E.source))
  refine ⟨hsFast.trans (dressedSourceFastScale_spec E.source).2.2.2.2, ?_⟩
  intro W hsW hbW F
  have hsetup (z : DressedSourceParameter s.val b) :
      sourceFastSetup F z = E.physicalSetup z :=
    lastMode_sourceFastSetup_eq_exactZero_of_data F E z z rfl rfl rfl
  refine ⟨hsetup, fun Kf hcov z x => (hcov z x).trans ?_⟩
  exact lastMode_sourceFastSpatial_eq_of_setup F E.toFast z z (hsetup z) x

/-- The initial comparison and vacuum estimates can use one endpoint
degree parameter exactly when the first-step weight pays four times
the reserve. The vacuum reserve is strictly greater than one 
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_exists_endpointDegreeParameter_iff (ρ c : ℝ) (hρ : 1 < ρ) :
    (∃ ε : ConditionalRGDegreeParameter, ρ ≤ ε.val⁻¹ ∧ 4 / ε.val ≤ c) ↔ 4 * ρ ≤ c := by
  constructor
  · rintro ⟨ε, hρε, hc⟩
    rw [div_eq_mul_inv] at hc
    exact (mul_le_mul_of_nonneg_left hρε (by norm_num)).trans hc
  · intro hc
    refine ⟨⟨ρ⁻¹, inv_pos.mpr (zero_lt_one.trans hρ), inv_lt_one_of_one_lt₀ hρ⟩, ?_, ?_⟩
    · simp
    · simpa only [div_eq_mul_inv, inv_inv] using hc

end TiltedIsing.Impl.Transfer
