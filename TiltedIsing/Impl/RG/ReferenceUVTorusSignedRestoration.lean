-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusBarePotentialChart
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Tactic

/-! # Signed restoration of a marked coefficient

Restore the independent translation on the bare
Haar law before applying a coefficient projection. The phase on the
restored term uses the retained occurrences, including repetitions
of a site on collision diagonals.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Restore absolute positions before the marked covariance is
evaluated. The density acquires the character of the output slots. -/
theorem referenceUV_bareMarkedDensity_restoreLift
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    A.markedDensity L hL M h n S H (referenceUV_restoreLift L p) =
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ referenceUV_bareOutputSites s) *
        A.markedDensity L hL M h n S H p.2 := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let t := referenceUV_squareCellLift L p.1
  let y := fun i => p.2 i + t
  let a := referenceUV_restoreLiftImages L p
  have he : referenceUV_restoreLift L p = fun i => y i + referenceUV_imageDisplacement L (a i) :=
    funext (referenceUV_restoreLift_apply_eq_add_image L p)
  change A.markedDensity L hL M h n S H (referenceUV_restoreLift L p) =
    referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s) * A.markedDensity L hL M h n S H p.2
  rw [he, referenceUV_bareMarkedDensity_add_siteImages]
  congr 1
  unfold ReferenceUVSelectedCoefficient.markedDensity
  congr 1
  ext i k
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · have hd : A.blackPosition y i - A.whitePosition y k =
        A.blackPosition p.2 i - A.whitePosition p.2 k :=
      add_sub_add_right_eq_sub _ _ _
    rw [hd]
  · rfl

/-- Recover an unpinned projected coefficient from the restored
pinned Haar chart and its transported density. -/
theorem referenceUV_restoreLift_weightedPushforward
    {n : ℕ} (L : ℝ) [Fact (0 < L)] (j : Fin (n+1))
    {Y : Type*} [MeasurableSpace Y]
    (keep : (Fin (n+1) → ℝ × ℝ) → Y) (hk : Measurable keep)
    (F : (Fin (n+1) → ℝ × ℝ) → ℂ)
    (hF : Integrable F
      (Measure.pi fun _ : Fin (n+1) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))) :
    let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L j)
    let full := Measure.pi fun _ : Fin (n+1) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (m.withDensityᵥ (F ∘ referenceUV_restoreLift L)).map (keep ∘ referenceUV_restoreLift L) =
      (full.withDensityᵥ F).map keep := by
  let e := referenceUV_restoreLift (I := Fin (n+1)) L
  let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L j)
  let full := Measure.pi fun _ : Fin (n+1) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have h := referenceUV_restoreLift_measurePreserving L j
  have heF : Integrable (F ∘ e) m := h.integrable_comp_of_integrable hF
  change (m.withDensityᵥ (F ∘ e)).map (keep ∘ e) = (full.withDensityᵥ F).map keep
  ext A hA
  rw [VectorMeasure.map_apply _ (hk.comp h.measurable) hA, VectorMeasure.map_apply _ hk hA,
    withDensityᵥ_apply heF ((hk.comp h.measurable) hA),
    withDensityᵥ_apply hF (hk hA)]
  change (∫ x, F (e x) ∂m.restrict (e ⁻¹' (keep ⁻¹' A))) =
    ∫ y, F y ∂full.restrict (keep ⁻¹' A)
  have heMap : (m.restrict (e ⁻¹' (keep ⁻¹' A))).map e =
      full.restrict (keep ⁻¹' A) := by
    rw [← Measure.restrict_map h.measurable (hk hA), h.map_eq]
  rw [← heMap]
  apply (integral_map h.measurable.aemeasurable ?_).symm
  rw [heMap]
  exact hF.aestronglyMeasurable.restrict

/-- The interaction potential product is invariant when a common
Haar translation is restored to all bare sites. -/
theorem referenceUV_barePotentialDensity_restoreLift
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
    referenceUV_barePotentialDensity L v (referenceUV_restoreLift L p) =
      referenceUV_barePotentialDensity L v p.2 := by
  let Q := referenceUV_toSquareTorus L
  apply Finset.prod_congr rfl
  intro k _
  have hq (i : Fin (2*r+q)) : Q (referenceUV_restoreLift L p i) = Q (p.2 i) + p.1 :=
    referenceUV_squareCellLift_quotient L _
  congr 1
  change Q (referenceUV_restoreLift L p (referenceUV_barePair k 0)) -
    Q (referenceUV_restoreLift L p (referenceUV_barePair k 1)) =
      Q (p.2 (referenceUV_barePair k 0)) - Q (p.2 (referenceUV_barePair k 1))
  rw [hq, hq, add_sub_add_right_eq_sub]

/-- Restore a marked contribution of the reference action, including
the interaction potentials and the signed projection onto retained slots. -/
theorem referenceUV_restoreLift_marked_pushforward
    {r q f : ℕ} [Nonempty (Fin (r+q))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    let F := fun x => P x * D x
    let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (u j))
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (m.withDensityᵥ (fun p =>
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * F p.2)).map
        (fun p => referenceUV_restoreLift L p ∘ u) =
      (full.withDensityᵥ F).map (fun x => x ∘ u) := by
  let u := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
  let F := fun x => P x * D x
  let keep := fun x : ReferenceUVBarePositions r q => x ∘ u
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hP (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      P (referenceUV_restoreLift L p) = P p.2 := referenceUV_barePotentialDensity_restoreLift L v p
  have hF (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      F (referenceUV_restoreLift L p) =
        referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * F p.2 := by
    have hD : D (referenceUV_restoreLift L p) =
        referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * D p.2 :=
      referenceUV_bareMarkedDensity_restoreLift L hL v χ s j M h n S H p
    simp only [F, hP, hD]
    ring
  have hcontP : Continuous P := by
    unfold P referenceUV_barePotentialDensity
    apply continuous_finsetProd
    intro k _
    have hQ : Continuous (referenceUV_toSquareTorus L) := ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)
    exact (hv.comp hQ).comp ((continuous_apply _).sub (continuous_apply _))
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let μ := volume.restrict B
  let full := Measure.pi (fun _ : Fin (2*r+q) => μ)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hB : ∀ᵐ x ∂full, x ∈ Set.univ.pi (fun _ : Fin (2*r+q) => B) := by
    have hm : ∀ᵐ z ∂μ, z ∈ B := ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    have he (i : Fin (2*r+q)) : ∀ᵐ x ∂full, x i ∈ B :=
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (2*r+q) => μ) (i := i)).eventually hm
    filter_upwards [Filter.eventually_all.mpr he] with x hx
    exact fun i _ => hx i
  have hFi : Integrable F full := by
    rw [← Measure.restrict_eq_self_of_ae_mem hB]
    exact (hcontP.mul (referenceUV_bareSelectedCoefficient_markedContinuous
      L hL v χ s j M h n S hS H)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have restore {m₀ : ℕ} (j₀ : Fin m₀)
      (π : (Fin m₀ → ℝ × ℝ) → ((Fin f ⊕ Fin q) → ℝ × ℝ)) (hπ : Measurable π)
      (G : (Fin m₀ → ℝ × ℝ) → ℂ)
      (hG : Integrable G (Measure.pi fun _ : Fin m₀ => μ)) :
      let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L j₀)
      (m.withDensityᵥ (G ∘ referenceUV_restoreLift L)).map (π ∘ referenceUV_restoreLift L) =
        ((Measure.pi fun _ : Fin m₀ => μ).withDensityᵥ G).map π := by
    cases m₀ with
    | zero => exact Fin.elim0 j₀
    | succ m₀ => exact referenceUV_restoreLift_weightedPushforward L j₀ π hπ G hG
  have hh := restore (u j) keep hkeep F hFi
  simp_rw [Function.comp_def, hF] at hh
  exact hh

end TiltedIsing.Impl.RG
