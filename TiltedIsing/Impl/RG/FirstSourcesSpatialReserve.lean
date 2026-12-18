-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSpatialCumulants
public import TiltedIsing.Impl.RG.FirstSourcesCanonicalCriterion
import Mathlib.Tactic

/-! # Sharing the canonical size reserve with mixed spatial sources

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. A source exponential and the marked spatial traversal
consume additive parts of the existing canonical geometric reserve.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The canonical geometric reserve pays both the actual edge-source
multiplier and the spatial marked comparison. The hypothesis expresses
only an internal allocation of an already proved reserve. -/
theorem firstSourceCanonical_spatialActivity_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius b a reserve c ρ : ℝ)
    (hc : 0 ≤ c) (hreserve : ρ + 12*a ≤ 12*reserve)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (A : (HexVertex × HexVertex) → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (p : FirstTreeCanonicalInput) :
    firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ radius b a c
      (fun p => rgPlanarPatternSourceMultiplier p.1 A *
        firstTreeCanonicalInputCoefficient Q D.weights twist p) W B p ≤
      firstTreeCanonicalNodeActivity Q L T D twist ζ radius b reserve c W B p := by
  have hm : ‖rgPlanarPatternSourceMultiplier p.1 A‖ ≤
      Real.exp (ρ*(rgPlanarPatternSize p.1 : ℝ)) := by
    unfold rgPlanarPatternSourceMultiplier
    rw [norm_prod]
    calc
      _ ≤ ∏ e ∈ rgPlanarPatternEdges p.1, Real.exp ρ := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro e he
        exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hA e))
      _ = _ := by
        rw [Finset.prod_const,← Real.exp_nat_mul,rgPlanarPatternEdges_card]
        congr 1
        ring
  let E := firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
    D ζ radius b (2*Real.exp 1*c)
      (firstTreeCanonicalInputCoefficient Q D.weights twist p) W B
  have hE : 0 ≤ E := firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _
    (by positivity) _ _ _
  have he : firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
      D ζ radius b (2*Real.exp 1*c)
      (rgPlanarPatternSourceMultiplier p.1 A * firstTreeCanonicalInputCoefficient Q D.weights twist p)
      W B = ‖rgPlanarPatternSourceMultiplier p.1 A‖*E := by
    simp only [firstTreePaddedPatchEnvelope,mul_div_assoc,norm_mul,mul_assoc,E]
  apply ENNReal.ofReal_le_ofReal
  change firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
    D ζ radius b (2*Real.exp 1*c)
      (rgPlanarPatternSourceMultiplier p.1 A * firstTreeCanonicalInputCoefficient Q D.weights twist p)
      W B * Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)) ≤
    E * Real.exp (12*reserve*(rgPlanarPatternSize p.1 : ℝ))
  rw [he]
  calc
    _ ≤ Real.exp (ρ*(rgPlanarPatternSize p.1 : ℝ))*E*
        Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)) := by
      gcongr
    _ = E * Real.exp ((ρ+12*a)*(rgPlanarPatternSize p.1 : ℝ)) := by
      rw [add_mul,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hreserve (by positivity))) hE

end TiltedIsing.Impl.RG
