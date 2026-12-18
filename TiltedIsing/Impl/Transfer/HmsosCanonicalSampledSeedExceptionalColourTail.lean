-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedColourGauge
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledWeightedSourceTails
import Mathlib.Tactic

/-! # Diameter-weighted exceptional ultraviolet tail with two colours -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The physical projected tuple bound can be transferred to all real
colour gauges at once. The degree guard uses the geometric mean of the
two exterior weights. The reflected diameter uses the existing
exceptional-tail size reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVExceptionalTorus_weightedMass_le_of_colourProduct
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (cutoff : ℝ)
    (outputs : Finset (Finset (Fin (2 * d))))
    {q rB rW c cD b B : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hguard : q * Real.sqrt |rB * rW| ≤ c)
    (hcD : 0 ≤ cD) (hb : 0 < b) (hB : 0 ≤ B)
    (hreserve : cD * Real.sqrt (2 * D.shapeConstant) ≤ 2 * b)
    (hsize : (B / b) ^ 2 ≤ (T.scale : ℝ)) :
    let Aₜ := torusFirstStepProjectSources T E A
    let exceptional := (hmsosSampledUVRegularTorusSet T E cutoff)ᶜ
    let row (sB sW : ℝ) (i : HmsosSampledUVTorusTuple T E) U :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
          S.family S.member y out U sB sW i
    (∑' i : HmsosSampledUVTorusTuple T E, if i ∈ exceptional then
      ∑ U, ENNReal.ofReal ‖row (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i U‖
      else 0) ≤ ENNReal.ofReal (Real.exp (-(4 * b) * Real.sqrt (T.scale : ℝ))) * ENNReal.ofReal B →
    (∑ U ∈ outputs, ENNReal.ofReal (hmsosSampledUVSourceOutputWeight out q cD U) *
      ∑' i : exceptional, ENNReal.ofReal ‖row rB rW i.val U‖) ≤
        ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ))) := by
  intro Aₜ exceptional row hraw
  apply hmsosSampledUVSourceTail_weightedMass_le_of_degreeMass D hT out outputs
    (fun i : exceptional => row rB rW i.val) hq hcD hb hB hreserve hsize
  calc
    _ = ∑' i : exceptional, ∑ U ∈ outputs, ENNReal.ofReal (q ^ U.card * ‖row rB rW i.val U‖) := by
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.ofReal_mul (pow_nonneg hq _)]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ∑' i : exceptional, ∑ U, ENNReal.ofReal
        ‖row (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i.val U‖ := by
      refine ENNReal.tsum_le_tsum fun i => (Finset.sum_le_sum fun U _ => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ outputs))
      apply ENNReal.ofReal_le_ofReal
      dsimp only [row]
      rw [norm_mul, norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (hmsosSampledUVProjectedTorusTuple_weightedNorm_le_of_colourProduct D β ξ hT
          cut.cutoff.weights cut S.family S.member y out hq hc hguard i.val U) (norm_nonneg _)
    _ ≤ _ := by
      rw [tsum_subtype exceptional (fun i =>
        ∑ U, ENNReal.ofReal ‖row (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i U‖)]
      simpa only [Set.indicator] using hraw

end TiltedIsing.Impl.Transfer
