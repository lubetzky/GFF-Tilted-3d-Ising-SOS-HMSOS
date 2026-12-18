-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearProbeLimit
import all TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearProbeLimit
import Mathlib.Tactic

/-! # Fixed-cutoff period limit of a tested mixed selection -/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG

/-- The pinned form of a single mixed selection admits the same
moving Fourier tests as the sum of selections. Its limiting value is
the signed mass of the corresponding planar selection. -/
theorem referencePlanar_widthBilinearSelection_pair_tendsto {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (F : ℝ → ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hF : ∀ l, Measurable (F l)) (hB : ∀ l x, ‖F l x‖ ≤ 1)
    (hlim : ∀ x, Tendsto (fun l => F l x) atTop (𝓝 1)) :
    Tendsto (fun l : ℝ =>
      let T := referencePlanar_bilinearSide l / w
      let hT := div_pos (referencePlanar_bilinearSide_pos l) hw
      let L := w * T
      let hL := mul_pos hw hT
      let v := referencePlanar_widthTorusPotential T w hT hw
      ∫ᵛ x, F l x ∂[ContinuousLinearMap.mul ℝ ℂ;
        (referenceUV_bilinearSelectedCoefficient L v χ s j).anchoredLog L hL M h n j])
      atTop (𝓝 (referencePlanar_widthBilinearSelectedLog w χ s j h n univ)) := by
  let m := referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)
  let f₀ := referencePlanar_widthBilinearSelectedDensity w χ s j h n
  let W := fun x : ReferenceUVBarePositions r q =>
    referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite s i))
  let P := referencePlanar_widthBilinearSelectedLog w χ s j h n
  let L := referencePlanar_bilinearSide
  let G (l : ℝ) := referencePlanar_widthBilinearLiftedDensity w (L l)
    (referencePlanar_bilinearSide_pos l) M h n χ s j
  let A (l : ℝ) := if w ≤ L l then G l else 0
  let Q (l : ℝ) := (m.withDensityᵥ (A l)).map W
  have hW : Measurable W := (referenceUV_reanchor_measurable j).comp
    (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_bareOutputSite s i))
  obtain ⟨hf₀,hG⟩ := referencePlanar_widthBilinearSelection_tendsto w hw M h n hM χ s j
  have hA (l : ℝ) : Integrable (A l) m := by
    unfold A
    split_ifs with hl
    · exact referencePlanar_widthBilinearLiftedDensity_integrable w _ hw
        (referencePlanar_bilinearSide_pos l) hl M h n χ s j
    · exact integrable_zero _ _ _
  have hfin (a : ReferenceUVBarePositions r q → ℂ) (ha : Integrable a m) :
      IsFiniteMeasure ((m.withDensityᵥ a).map W).variation := by
    have : IsFiniteMeasure (m.withDensityᵥ a).variation := by
      rw [Measure.variation_withDensityᵥ ha]
      exact ⟨by simpa using! ha.2⟩
    infer_instance
  haveI : IsFiniteMeasure P.variation := hfin f₀ hf₀
  haveI (l : ℝ) : IsFiniteMeasure (Q l).variation := hfin (A l) (hA l)
  have hlarge : ∀ᶠ l : ℝ in atTop, w ≤ L l :=
    referencePlanar_bilinearSide_tendsto.eventually_ge_atTop w
  have hΔ : Tendsto (fun l => (P - Q l).variation univ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hlarge] with l hl
    change (((m.withDensityᵥ f₀).map W) - ((m.withDensityᵥ (A l)).map W)).variation univ ≤ _
    have he : A l = G l := ite_eq_left hl
    rw [he]
    exact referencePlanar_variation_map_sub_le m hf₀ (he ▸ hA l) hW
  refine (bilinearPair_tendsto_of_variation Q P hΔ F hF hB hlim).congr' ?_
  filter_upwards [hlarge] with l hl
  have hT : 0 < L l / w := div_pos (referencePlanar_bilinearSide_pos l) hw
  have hEq := referencePlanar_widthBilinearAnchoredLog_eq_lifted w (L l / w) hw hT
    ((one_le_div hw).mpr hl) M h n χ s j
  change (∫ᵛ x, F l x ∂[ContinuousLinearMap.mul ℝ ℂ; Q l]) = _
  congr 1
  rw [hEq]
  unfold Q A G
  rw [ite_eq_left hl]
  congr 2
  have harg : (⟨L l, referencePlanar_bilinearSide_pos l⟩ : {x : ℝ // 0 < x}) =
      ⟨w * (L l / w), mul_pos hw hT⟩ :=
    Subtype.ext (mul_div_cancel₀ (L l) hw.ne').symm
  exact congrArg (fun S : {x : ℝ // 0 < x} =>
    referencePlanar_widthBilinearLiftedDensity w S.val S.property M h n χ s j) harg

end TiltedIsing.Impl.RG
