-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! # Change of anchor for the bare Haar product

The bare sites carry one Haar coordinate per density or source. Pinning
one coordinate by a Dirac measure is equivalent to pushing all Haar
coordinates into the corresponding relative frame. The pinned law is
therefore preserved by changing relative frame.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Haar measure on independent positions, with one site fixed. -/
@[expose] noncomputable def referenceUV_pinnedHaar {G : Type*} [MeasurableSpace G]
    [Zero G] {n : ℕ} (μ : Measure G) (j : Fin n) : Measure (Fin n → G) :=
  Measure.pi fun i => if i = j then Measure.dirac 0 else μ

private theorem pinnedHaar_eq_map_full
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant] {n : ℕ}
    (j : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) => μ)).map (referenceUV_reanchor j) =
      (μ Set.univ) • referenceUV_pinnedHaar μ j := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) j
  let ν := Measure.pi (fun _ : Fin n => μ)
  let h := fun (p : G × (Fin n → G)) => (p.1, p.2 - fun _ => p.1)
  let z := fun (p : G × (Fin n → G)) => ((0 : G), p.2)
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
  have hzmeas : Measurable z := measurable_const.prodMk measurable_snd
  have hz : (μ.prod ν).map z = (μ Set.univ) • ((Measure.dirac 0).prod ν) := by
    change (μ.prod ν).map (Prod.map (fun _ => (0 : G)) id) = _
    rw [← Measure.map_prod_map μ ν measurable_const measurable_id, Measure.map_id,
      Measure.map_const, Measure.prod_smul_left]
  have he : (e : (Fin (n+1) → G) → G × (Fin n → G)) ∘ referenceUV_reanchor j =
      z ∘ h ∘ e := by
    funext x
    apply Prod.ext
    · change x j - x j = 0
      exact sub_self _
    · rfl
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable (referenceUV_reanchor_measurable j), he,
    ← Measure.map_map hzmeas (hh.measurable.comp e.measurable),
    ← Measure.map_map hh.measurable e.measurable, hm, hh.map_eq, hz, Measure.map_smul _ e.measurable.aemeasurable, hpin]

/-- Changing the pin of a product of finite translation-invariant
measures preserves the Haar product on the remaining relative positions. -/
theorem referenceUV_pinnedHaar_map_reanchor
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant] {n : ℕ}
    (hμ : μ Set.univ ≠ 0) (j k : Fin (n+1)) :
    (referenceUV_pinnedHaar μ j).map (referenceUV_reanchor k) =
      referenceUV_pinnedHaar μ k := by
  suffices h : (μ Set.univ) • (referenceUV_pinnedHaar μ j).map (referenceUV_reanchor k) =
      (μ Set.univ) • referenceUV_pinnedHaar μ k by
    have hh := congrArg ((μ Set.univ)⁻¹ • ·) h
    simpa only [smul_smul, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _), one_smul] using hh
  rw [← Measure.map_smul _ (referenceUV_reanchor_measurable k).aemeasurable, ← pinnedHaar_eq_map_full μ j, ← pinnedHaar_eq_map_full μ k,
    Measure.map_map (referenceUV_reanchor_measurable k) (referenceUV_reanchor_measurable j)]
  congr 1
  funext x
  exact referenceUV_reanchor_reanchor j k x

end TiltedIsing.Impl.RG
