-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSetwiseLimit
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointEvaluation

/-! # Width-frame endpoint convergence

The weighted cutoff estimate from the width-family endpoint implies the
setwise frame limit on all measurable sets, including collision sets. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The width-family geometric cutoff estimate supplies the orderwise limit
in the frame series; only a summable uniform order majorant remains. -/
theorem referencePlanar_widthFrameLimit_of_endpoint_estimates
    (width κ ε : ℝ) (hκ : 0 ≤ κ) (f : ℕ) (hf : 2 ≤ f ∧ Even f)
    (α : Fin f → Bool × Bool) (g : ℂ) (hg : g ≠ 0)
    (μ : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hu : ∀ N, (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (hs : ∀ N, (∑' n, (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (he : (∑' n, (g^(n+1) • μ n).variation univ) ≠ ⊤)
    (b : ℕ → ℝ≥0∞) (hb : (∑' n, b n) ≠ ⊤)
    (hbound : ∀ N n S, ‖(g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) S‖ₑ ≤ b n)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hBt : B ≠ ⊤)
    (hlim : ∀ n N,
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ n -
        referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
          (Sum.inl ⟨0, by omega⟩)).variation) ≤
      (2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(n+1)))*(3/4 : ℝ≥0∞)^N*
        (1-3/4 : ℝ≥0∞)⁻¹) :
    ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
          width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu N) S) atTop
      (nhds ((g⁻¹ • referenceUV_sumCoefficients (fun n => g^(n+1) • μ n) he) S)) := by
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have ht : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hbfin (n : ℕ) : b n ≠ ⊤ := ne_top_of_le_ne_top hb (ENNReal.le_tsum n)
  have hreal : ∀ N n S, ‖(g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) S‖ ≤ (b n).toReal := by
    intro N n S
    simpa only [toReal_enorm] using (ENNReal.toReal_le_toReal enorm_ne_top (hbfin n)).2 (hbound N n S)
  apply referencePlanar_frameLimit_of_weighted_geometric _ μ g hg hu hs he
    (fun n => (b n).toReal) (ENNReal.summable_toReal hb) hreal
    (referencePlanar_steinerWeight κ) (referencePlanar_steinerWeight_one_le κ hκ)
    (fun n => (2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(n+1)))*(1-3/4 : ℝ≥0∞)⁻¹)
    (by
      intro n
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hBt)
          (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hγ))))
        (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr ht)))) (3/4) ht
  intro n N
  exact (hlim n N).trans_eq (by ring)

end TiltedIsing.Impl.RG
