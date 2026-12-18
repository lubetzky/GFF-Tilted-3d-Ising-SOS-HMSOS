-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusAnchorHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # Restoring the spatial anchor in a density pairing -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The full Haar product sends the anchor and the relative positions
to independent measures. The anchor has its original Haar mass and
the relative positions have the pinned law of the UV readout. -/
theorem referenceDensity_fullHaar_map_anchor_and_relative
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant] {n : ℕ}
    (j : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) => μ)).map
        (fun x => (x j, referenceUV_reanchor j x)) =
      μ.prod (referenceUV_pinnedHaar μ j) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) j
  let E : (G × (Fin (n+1) → G)) ≃ᵐ (G × (G × (Fin n → G))) :=
    (MeasurableEquiv.refl G).prodCongr e
  let ν := Measure.pi (fun _ : Fin n => μ)
  let h := fun (p : G × (Fin n → G)) => (p.1, p.2 - fun _ => p.1)
  let z := fun (p : G × (Fin n → G)) => (p.1, ((0 : G), p.2))
  have hm : ((Measure.pi (fun _ : Fin (n+1) => μ)).map e) = μ.prod ν :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) j).map_eq
  have hpin : (referenceUV_pinnedHaar μ j).map e = (Measure.dirac 0).prod ν := by
    unfold referenceUV_pinnedHaar
    let m (i : Fin (n+1)) := if i = j then Measure.dirac (0 : G) else μ
    have (i : Fin (n+1)) : IsFiniteMeasure (m i) := by
      by_cases hi : i = j <;> simp [m, hi] <;> infer_instance
    change (Measure.pi m).map e = _
    rw [(measurePreserving_piFinSuccAbove m j).map_eq]
    simp [m, Fin.succAbove_ne, ν]
  have hh : MeasurePreserving h (μ.prod ν) (μ.prod ν) :=
    MeasurePreserving.skew_product (g := fun x y => y - fun _ => x)
      (MeasurePreserving.id μ) (by
        exact measurable_snd.sub (Measurable.of_eval fun _ => measurable_fst))
      (Filter.Eventually.of_forall fun t => map_sub_right_eq_self ν (fun _ => t))
  have hzmeas : Measurable z := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hzmap : (μ.prod ν).map z = μ.prod ((Measure.dirac (0 : G)).prod ν) := by
    have hν : ν.map (fun y => ((0 : G), y)) = (Measure.dirac (0 : G)).prod ν :=
      (Measure.dirac_prod (ν := ν) 0).symm
    change (μ.prod ν).map (Prod.map id (fun y => ((0 : G), y))) = _
    rw [← hν]
    conv_rhs => rw [← Measure.map_id (μ := μ)]
    exact (Measure.map_prod_map μ ν (f := id) (g := fun y => ((0 : G), y))
      measurable_id (measurable_const.prodMk measurable_id)).symm
  let F := fun x : Fin (n+1) → G => (x j, referenceUV_reanchor j x)
  have hF : Measurable F := (measurable_pi_apply j).prodMk (referenceUV_reanchor_measurable j)
  have he : E ∘ F = z ∘ h ∘ e := by
    funext x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change x j - x j = 0
        exact sub_self _
      · rfl
  apply E.measurableEmbedding.map_injective
  rw [Measure.map_map E.measurable hF, he, ← Measure.map_map hzmeas (hh.measurable.comp e.measurable),
    ← Measure.map_map hh.measurable e.measurable, hm, hh.map_eq, hzmap]
  change μ.prod ((Measure.dirac (0 : G)).prod ν) =
    (μ.prod (referenceUV_pinnedHaar μ j)).map (Prod.map id e)
  haveI : IsFiniteMeasure (referenceUV_pinnedHaar μ j) := by
    unfold referenceUV_pinnedHaar
    let m (i : Fin (n+1)) := if i = j then Measure.dirac (0 : G) else μ
    have (i : Fin (n+1)) : IsFiniteMeasure (m i) := by
      by_cases hi : i = j <;> simp [m, hi] <;> infer_instance
    change IsFiniteMeasure (Measure.pi m)
    infer_instance
  rw [← Measure.map_prod_map μ (referenceUV_pinnedHaar μ j) measurable_id e.measurable,
    Measure.map_id, hpin]

/-- Read a translation-invariant density through the pinned law by
integrating the translated source test over the full Haar anchor. -/
theorem referenceDensity_integral_eq_restoredAnchor
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant] {n : ℕ}
    (j : Fin (n+1)) (K T : (Fin (n+1) → G) → ℂ)
    (hi : Integrable (fun p : G × (Fin (n+1) → G) =>
      T (fun i => p.2 i + p.1) * K p.2) (μ.prod (referenceUV_pinnedHaar μ j))) :
    (∫ x, T x * K (referenceUV_reanchor j x) ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫ z, (∫ a, T (fun i => z i + a) ∂μ) * K z ∂referenceUV_pinnedHaar μ j := by
  let ν := referenceUV_pinnedHaar μ j
  haveI : IsFiniteMeasure ν := by
    let m (i : Fin (n+1)) := if i = j then Measure.dirac (0 : G) else μ
    have (i : Fin (n+1)) : IsFiniteMeasure (m i) := by
      by_cases hk : i = j <;> simp [m, hk] <;> infer_instance
    change IsFiniteMeasure (Measure.pi m)
    infer_instance
  let F := fun p : G × (Fin (n+1) → G) => T (fun i => p.2 i + p.1) * K p.2
  let e := fun x : Fin (n+1) → G => (x j, referenceUV_reanchor j x)
  let μfull := Measure.pi (fun _ : Fin (n+1) => μ)
  have he : Measurable e := (measurable_pi_apply j).prodMk (referenceUV_reanchor_measurable j)
  have hm : μfull.map e = μ.prod ν := referenceDensity_fullHaar_map_anchor_and_relative μ j
  have hi' : Integrable F (μfull.map e) := hm.symm ▸ hi
  calc
    _ = ∫ x, F (e x) ∂μfull := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      have hx : (fun i => referenceUV_reanchor j x i + x j) = x := by
        funext i
        exact sub_add_cancel _ _
      simp only [F, e, hx]
    _ = ∫ p, F p ∂μ.prod ν :=
      (integral_map he.aemeasurable hi'.aestronglyMeasurable).symm.trans (by rw [hm])
    _ = _ := by
      rw [integral_prod_symm F hi]
      simp only [F, integral_mul_const]

end TiltedIsing.Impl.RG
