-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalEndpoint
import Mathlib.Tactic

/-! # Same-endpoint transport for the initial mark -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Endpoint scalar in the unit position chart, before inverse position
transport. It includes the factor (g/\Delta) omitted from the frame series. -/
@[expose] noncomputable def referencePlanar_p115_frameScale
    (D : AdaptedInfraredCutoffData) (g : ℂ) {f : ℕ} (α : Fin f → Bool × Bool) : ℂ :=
  let s := infraredScale D.shell 0
  let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
  let J := s^2 / Δ
  let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
  (J : ℂ) * (g / (Δ : ℂ)) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹

/-- The width-frame limit and its finite-band summability identify the
limit of the actual physical series using the same measures as the mark. -/
theorem referencePlanar_p115_endpoint_of_frameLimit
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff) (g : ℂ)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let s := infraredScale D.shell 0
    let Δ := |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let t := g / (Δ : ℂ)
    let w := s / Real.sqrt Δ
    ∀ (hu : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, (t^n • referencePlanar_widthCoefficient (r := n+1)
        w Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤),
    (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
      MeasurableSet S → Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => t^n • referencePlanar_widthCoefficient (r := n+1)
            w Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu f hf α N) S)
        atTop (nhds (W f α S))) →
    ReferencePlanarP115Endpoint D g (fun f α =>
      (referencePlanar_p115_frameScale D g α • referencePlanar_retainedEndpoint W f α).map
        (fun x => referencePlanar_p115_positionInverse D ∘ x)) := by
  intro s Δ t w hu hW
  let E (f : ℕ) (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := referencePlanar_p115_positionInverse D ∘ x
  have hm (f : ℕ) : Measurable (E f) :=
    Measurable.of_eval fun i => (referencePlanar_p115_positionInverse D).continuous.measurable.comp
      (measurable_pi_apply i)
  have horder (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N n :
      g^(n+1) • referencePlanar_p115_chartCoefficient D n N α (Sum.inl ⟨0, by omega⟩) =
        (referencePlanar_p115_frameScale D g α •
          (t^n • referencePlanar_widthCoefficient (r := n+1)
            w Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))).map (E f) := by
    unfold referencePlanar_p115_chartCoefficient
    rw [← VectorMeasure.map_smul, referencePlanar_p115_physicalCoefficient_rescaled D hχ]
    rfl
  have hsum (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N :
      (∑' r, (g^(r+1) • referencePlanar_p115_chartCoefficient D r N α
        (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
    simp_rw [horder f hf α N]
    apply ne_top_of_le_ne_top (b := ‖referencePlanar_p115_frameScale D g α‖ₑ *
      ∑' n, (t^n • referencePlanar_widthCoefficient (r := n+1)
        w Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ)
    · exact ENNReal.mul_ne_top enorm_ne_top (hu f hf α N)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    refine (VectorMeasure.variation_map_le univ).trans_eq ?_
    rw [Measure.map_apply (hm f) MeasurableSet.univ, preimage_univ,
      VectorMeasure.variation_smul, Measure.smul_apply]
    rfl
  refine ⟨hsum, ?_⟩
  intro f hf α S hS
  dsimp only
  rw [VectorMeasure.map_apply _ (hm f) hS, referencePlanar_retainedEndpoint, ite_eq_left hf]
  simp only [smul_apply, smul_eq_mul]
  refine ((hW f hf α ((E f) ⁻¹' S) (hm f hS)).const_mul
    (referencePlanar_p115_frameScale D g α)).congr (fun N => ?_)
  change referencePlanar_p115_frameScale D g α *
      (∑' n, (t^n • referencePlanar_widthCoefficient (r := n+1)
        w Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) ((E f) ⁻¹' S)) =
    ∑' n, (g^(n+1) • referencePlanar_p115_chartCoefficient D n N α
      (Sum.inl ⟨0, by omega⟩)) S
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [horder f hf α N n, VectorMeasure.map_apply _ (hm f) hS, smul_apply, smul_eq_mul]

end TiltedIsing.Impl.RG
