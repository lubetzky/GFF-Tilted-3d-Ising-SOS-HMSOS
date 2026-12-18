-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothingLinear
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSmoothing
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

/-! # The order-by-order smoothed scalar norm of the actual reference family -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The finite complex Haar measure with a continuous potential density. -/
theorem referenceUV_torusContinuousDensity_finiteVariation (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation := by
  have hi : Integrable v (volume : Measure (ReferenceUVSquareTorus L)) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  rw [Measure.variation_withDensityᵥ hi]
  apply isFiniteMeasure_withDensity
  exact (show (∫⁻ x, ‖v x‖ₑ) < ⊤ from hi.2).ne

/-- The actual smoothed scalar coefficient with its two chirality labels.
Both the adjoint displacement pushforward and the smoothing act on
the signed measure. -/
@[expose] noncomputable def referenceUV_torusSmoothedScalarCoefficient
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    VectorMeasure (ReferenceUVSquareTorus L) ℂ :=
  letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    (referenceUV_torusCoefficient (r := r) L hL v χ (Fin.elim0 : Fin 0 → Bool × Bool) M h n j)

/-- The finite chirality sum of the scalar weighted variation, at
one fixed coupling order. -/
@[expose] noncomputable def referenceUV_torusSmoothedScalarOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool, ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
    ∂(referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv χ (.inr 1)).variation

/-- The smoothed coefficient has identical signed value in either
source frame. The two frames give the same oriented displacement. -/
theorem referenceUV_torusSmoothedScalarCoefficient_anchor_eq
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin 2 → Bool) (j k : Fin 0 ⊕ Fin 2) :
    referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv χ j =
      referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv χ k := by
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let D := referenceUV_torusScalarDisplacement L
  let U (a : Fin 0 ⊕ Fin 2) := referenceUV_torusCoefficient (r := r) L hL v χ α M h n a
  letI : Nonempty (Fin (r+2)) := ⟨⟨0,by omega⟩⟩
  have hU : U k = referenceUV_wrappedCoefficientReanchor L k (U j) :=
    referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h n j k
  have hD : (U j).map D = (U k).map D := by
    rw [hU, referenceUV_torusScalarDisplacement_map_reanchor]
  haveI := referenceUV_torusContinuousDensity_finiteVariation L v hv
  unfold referenceUV_torusSmoothedScalarCoefficient referenceUV_torusScalarSmoothDisplacement
  change referenceUV_torusScalarRightConvolve L (volume.withDensityᵥ v) ((U j).map D) =
    referenceUV_torusScalarRightConvolve L (volume.withDensityᵥ v) ((U k).map D)
  rw [hD]

/-- Each chirality component, in either frame, is bounded by its
coupling-order mass. -/
theorem referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (κ : ℝ) (χ : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
      ∂(referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv χ j).variation) ≤
      referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ := by
  rw [referenceUV_torusSmoothedScalarCoefficient_anchor_eq r L hL M h n v hv χ j (.inr 1)]
  exact Finset.single_le_sum (f := fun c : Fin 2 → Bool => ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
    ∂(referenceUV_torusSmoothedScalarCoefficient r L hL M h n v hv c (.inr 1)).variation)
      (fun _ _ => bot_le) (Finset.mem_univ χ)

end TiltedIsing.Impl.RG
