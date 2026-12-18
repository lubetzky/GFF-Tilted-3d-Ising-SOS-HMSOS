-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPinning
public import TiltedIsing.Impl.RG.ReferenceUVTorusSignedRestoration
import all TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPinnedPair
import all TiltedIsing.Impl.RG.ReferenceUVTorusBilinearMassProjection
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import Mathlib.Tactic

/-! # Restoring absolute positions of a selected mixed coefficient -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Signed Haar restoration of a marked bilinear term is the
full-cell pushforward. Every surviving position is kept. -/
theorem referenceUV_bilinearRestoreLift_marked_pushforward
    {r q f : ℕ} [Nonempty (Fin (r+q))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    let F := fun x => P x * D x
    let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (u j))
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (m.withDensityᵥ (fun p =>
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * F p.2)).map
        (fun p => referenceUV_restoreLift L p ∘ u) =
      (full.withDensityᵥ F).map (fun x => x ∘ u) := by
  let u := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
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
      referenceUV_bilinearMarkedDensity_restoreLift L hL v χ s j M h n S H p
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
    exact (hcontP.mul (referenceUV_bilinearSelectedCoefficient_markedContinuous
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

/-- The restoration of a single marked density, evaluated on
all lifted positions of its retained coefficient. -/
@[expose] noncomputable def referenceUV_bilinearRestoredMarkedMeasure
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  let K := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
  let μ := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (K j))
  (μ.withDensityᵥ (fun p =>
    referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ K) * (P p.2 * D p.2))).map
      (fun p => referenceUV_restoreLift L p ∘ K)

/-- Restoring a marked coefficient removes the choice of its pin. -/
theorem referenceUV_bilinearRestoredMarkedMeasure_anchor_eq {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H =
      referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s k S H := by
  exact (referenceUV_bilinearRestoreLift_marked_pushforward L hL v hv χ s j M h n S hS H).trans
    (referenceUV_bilinearRestoreLift_marked_pushforward L hL v hv χ s k M h n S hS H).symm

/-- Restore every marked summand of the ordered coefficient at the
specified fermion word. The measure represents the ordinary power
coefficient in the polarized coupling and source orders. -/
@[expose] noncomputable def referenceUV_torusRestoredOrderedBilinearCoefficient
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹ •
    ∑ s ∈ Finset.univ.filter
      (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bilinearRetainedWord χ s = α),
      let a := referenceUV_bilinearSelectedCoefficient L v χ s j
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.occurrences.blackVertex a.occurrences.whiteVertex,
        referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H

/-- Each restored BBF mark has finite variation before summation. -/
theorem referenceUV_bilinearRestoredMarkedMeasure_finiteVariation {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    IsFiniteMeasure (referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H).variation := by
  unfold referenceUV_bilinearRestoredMarkedMeasure
  rw [referenceUV_bilinearRestoreLift_marked_pushforward L hL v hv χ s j M h n S hS H]
  let m := Measure.pi fun _ : Fin (2*r+q) =>
    volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let a := referenceUV_bilinearSelectedCoefficient L v χ s j
  let F := fun x => referenceUV_barePotentialDensity L v x * a.markedDensity L hL M h n S H x
  have hF : Integrable F m :=
    by
      unfold m
      rw [← Measure.restrict_pi_pi]
      exact ((bilinearPotential_continuous L v hv).mul
        (referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H)
        ).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have : IsFiniteMeasure (m.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (show (∫⁻ x, ‖F x‖ₑ ∂m) < ⊤ from hF.2)⟩
  change IsFiniteMeasure ((m.withDensityᵥ F).map (fun x => x ∘ referenceUV_bareOutputSites s)).variation
  infer_instance

private theorem restored_sum_finite {I Y : Type*} [MeasurableSpace Y] (s : Finset I)
    (W : I → VectorMeasure Y ℂ) (hw : ∀ i ∈ s, IsFiniteMeasure (W i).variation) :
    IsFiniteMeasure (∑ i ∈ s, W i).variation := by
  have : IsFiniteMeasure (∑ i ∈ s, (W i).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i hi => (hw i hi).measure_univ_lt_top)
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s W)

/-- A restored incoming ordered coefficient has finite total variation,
as required for the product-measure contraction pairing. -/
theorem referenceUV_torusRestoredOrderedBilinearCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusRestoredOrderedBilinearCoefficient (r := r)
      L hL v χ α M h n j).variation := by
  unfold referenceUV_torusRestoredOrderedBilinearCoefficient
  have : IsFiniteMeasure (∑ s ∈ Finset.univ.filter
      (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bilinearRetainedWord χ s = α),
      let a := referenceUV_bilinearSelectedCoefficient L v χ s j
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.occurrences.blackVertex a.occurrences.whiteVertex,
        referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H).variation := by
    apply restored_sum_finite
    intro s _
    dsimp only
    apply restored_sum_finite
    intro S hS
    exact restored_sum_finite _ _ fun H _ =>
      referenceUV_bilinearRestoredMarkedMeasure_finiteVariation L hL v hv χ M h n s j S hS H
  infer_instance

/-- The restored ordered coefficient has the same value for any
surviving anchor used to construct it. -/
theorem referenceUV_torusRestoredOrderedBilinearCoefficient_anchor_eq
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v χ α M h n k := by
  unfold referenceUV_torusRestoredOrderedBilinearCoefficient
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S hS =>
    Finset.sum_congr rfl fun H _ => ?_
  exact referenceUV_bilinearRestoredMarkedMeasure_anchor_eq L hL v hv χ M h n s j k S hS H

/-- The measure with the combined potential and logarithmic density
uses the same pinned position law as the signed coefficient. -/
private theorem bilinearSelectedMarkedPushforward_eq_densityPushforward
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let a₀ := referenceUV_bilinearSelectedCoefficient L v χ s j
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := a₀.markedDensity L hL M h n S H
    ((a₀.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
        (referenceUV_reanchor j ∘ a₀.positions)) =
      ((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ (fun x => P x * D x)).map (fun x => x ∘ u) := by
  intro a₀ u P D
  let m := referenceUV_bareHaarOnLift L (u j)
  let F := fun x => P x * D x
  let p := fun x : ReferenceUVBarePositions r q => x ∘ u
  have hP := barePotential_continuous (r := r) (q := q) L v hv
  have hD := referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H
  have hI := referenceUV_bilinearSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H
  have hF : Integrable F m := pinnedHaar_integrable_continuous L hL (u j) F (hP.mul hD)
  have hPD : a₀.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ) = m.withDensityᵥ F :=
    referenceUV_withDensityᵥ_mul m P D
      (pinnedHaar_integrable_continuous L hL (u j) P hP) hD.measurable hI hF
  have hpin : ∀ᵐ x ∂m, x (u j) = 0 := by
    let m₀ (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
      if i = u j then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
    have hm (i : Fin (2*r+q)) : IsFiniteMeasure (m₀ i) := by
      unfold m₀
      split_ifs
      · infer_instance
      · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    change ∀ᵐ x ∂Measure.pi m₀, x (u j) = 0
    have hi : ∀ᵐ x ∂m₀ (u j), x = 0 := by simp [m₀, ae_dirac_eq]
    exact Measure.tendsto_eval_ae_ae.eventually hi
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hQ : (m.withDensityᵥ F).map p = (m.withDensityᵥ F).map (referenceUV_reanchor j ∘ p) := by
    ext T hT
    have hcomp := (referenceUV_reanchor_measurable j).comp hp
    rw [VectorMeasure.map_apply _ hp hT, VectorMeasure.map_apply _ hcomp hT,
      withDensityᵥ_apply hF (hp hT), withDensityᵥ_apply hF (hcomp hT)]
    congr 1
    apply Measure.restrict_congr_set
    filter_upwards [hpin] with x hx
    have he : referenceUV_reanchor j (p x) = p x := by
      funext i
      change x (u i) - x (u j) = x (u i)
      rw [hx, sub_zero]
    simp [Set.mem_preimage, Function.comp_apply, he]
  change (a₀.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ p) =
    (m.withDensityᵥ F).map p
  rw [hPD, hQ]

/-- Alternate fermion slots and symmetrize source slots after signed
Haar restoration of the exact ordered coefficient. -/
@[expose] noncomputable def referenceUV_torusRestoredBilinearCoefficient
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeBilinearCoefficient
    (fun χ' α' j' => referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v χ' α' M h n j')
    χ α j

/-- The restored mixed term is the signed Haar lift of its pinned
density pushforward. -/
theorem referenceUV_bilinearRestoredMarkedMeasure_eq_restoreDensity
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (hF : Integrable (fun x => referenceUV_barePotentialDensity L v x *
      (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x)
      (referenceUV_bareHaarOnLift L (referenceUV_bareOutputSites s j))) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x
    referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H =
      referenceUV_restoreCoefficient L
        (((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ F).map fun x => x ∘ u) := by
  intro u F
  let m := referenceUV_bareHaarOnLift L (u j)
  let T := ReferenceUVSquareTorus L
  let K := (Fin f ⊕ Fin q) → ℝ × ℝ
  let p := fun (x : ReferenceUVBarePositions r q) => x ∘ u
  let R := fun (a : T × K) => referenceUV_liftSign (referenceUV_restoreLiftImages L a)
  let b := Prod.map (id : T → T) p
  let B := ContinuousLinearMap.mul ℝ ℂ
  let τ := (referenceUV_haarCoefficient L).prod (m.withDensityᵥ F) B
  have hm (i : Fin (2*r+q)) : IsFiniteMeasure
      (if i = u j then Measure.dirac (0 : ℝ × ℝ) else volume.restrict (Metric.closedBall 0 (L/2))) := by
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have : IsFiniteMeasure m := by unfold m referenceUV_bareHaarOnLift; infer_instance
  have : IsFiniteMeasure (m.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    constructor
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
    simpa only [Measure.restrict_univ] using
      (show (∫⁻ x, ‖F x‖ₑ ∂m) < ⊤ from hF.2)
  have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by rw [haarCoefficient_variation]; infer_instance
  have : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hb : Measurable b := measurable_id.prodMap hp
  have hR : Measurable R := liftRestorationSign_measurable L
  have h1 (x : T × K) : ‖R x‖ ≤ 1 := by
    apply le_of_eq
    simpa using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L x))
  have hprod : τ = ((volume : Measure T).prod m).withDensityᵥ (fun x => F x.2) := by
    unfold τ referenceUV_haarCoefficient
    simpa only [one_mul] using referenceUV_coefficientProduct_of_densities
      (volume : Measure T) m (fun _ => (1 : ℂ)) F (integrable_const _) hF
  have hI : τ.Integrable (R ∘ b) :=
    Integrable.of_bound (hR.comp hb).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => h1 (b x))
  have hBase : Integrable (fun x : T × ReferenceUVBarePositions r q => F x.2)
      ((volume : Measure T).prod m) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℂ) (μ := (volume : Measure T))).mul_prod hF
  have hFI := hBase.mul_bdd (c := 1) (hR.comp hb).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => h1 (b x))
  have hd := referenceUV_withDensityᵥ_mul ((volume : Measure T).prod m) (fun x => F x.2)
    (R ∘ b) hBase (hR.comp hb) (hprod ▸ hI) hFI
  unfold referenceUV_restoreCoefficient
  change _ = (((referenceUV_haarCoefficient L).prod ((m.withDensityᵥ F).map p) B).withDensity R B).map
    (referenceUV_restoreLift L)
  rw [product_map_right _ _ p hp, referenceUV_map_withDensity_pullback τ b hb R hR 1 h1, hprod, hd]
  let η := ((volume : Measure T).prod m).withDensityᵥ (fun x => F x.2 * (R ∘ b) x)
  have hz : (η.map b).map (referenceUV_restoreLift L) = η.map (referenceUV_restoreLift L ∘ b) := by
    ext A hA
    have hr := referenceUV_restoreLift_measurable (I := Fin f ⊕ Fin q) L
    rw [VectorMeasure.map_apply _ hr hA, VectorMeasure.map_apply _ hb (hr hA),
      VectorMeasure.map_apply _ (hr.comp hb) hA]
    rfl
  change _ = (η.map b).map (referenceUV_restoreLift L)
  rw [hz]
  change ((((volume : Measure T).prod m).withDensityᵥ
    (fun x => (R ∘ b) x * F x.2)).map (referenceUV_restoreLift L ∘ b)) = _
  have he : (fun x : T × ReferenceUVBarePositions r q => (R ∘ b) x * F x.2) =
      fun x => F x.2 * (R ∘ b) x := by
    funext x
    exact mul_comm _ _
  rw [he]

private theorem bilinearRestoredMarkedMeasure_eq_restoreSelected
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let a := referenceUV_bilinearSelectedCoefficient L v χ s j
    referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H =
      referenceUV_restoreCoefficient L
        ((a.measure.withDensity (a.markedDensity L hL M h n S H)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ a.positions)) := by
  intro a
  rw [bilinearSelectedMarkedPushforward_eq_densityPushforward L hL v hv χ M h n s j S hS H]
  apply referenceUV_bilinearRestoredMarkedMeasure_eq_restoreDensity
  exact pinnedHaar_integrable_continuous L hL (referenceUV_bareOutputSites s j) _
    ((barePotential_continuous L v hv).mul
      (referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H))

set_option backward.isDefEq.respectTransparency false in
/-- Restore the whole ordered coefficient after summing the signed
marks. The input is the actual pinned coefficient in the chosen frame. -/
theorem referenceUV_torusRestoredOrderedBilinearCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_restoreCoefficient L
        (referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h n j) := by
  classical
  let U := {s // s ∈ referenceUV_bareSelections r q f}
  let A := Finset.univ.filter (fun s : U => referenceUV_bilinearRetainedWord χ s = α)
  let a := fun s : U => referenceUV_bilinearSelectedCoefficient L v χ s j
  let history := fun (s : U) (S : Finset (ForestPair (Fin (r+q)))) =>
    compatibleContractionHistories S.toList (a s).occurrences.blackVertex (a s).occurrences.whiteVertex
  let P := fun (s : U) (S : Finset (ForestPair (Fin (r+q))))
      (H : ContractionHistory (a s).contractedPairs S.toList.length) =>
    ((a s).measure.withDensity ((a s).markedDensity L hL M h n S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a s).positions)
  let c := ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹
  have hc : (c : ℂ) = ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ := by simp [c]
  have hreal (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) : c • μ = (c : ℂ) • μ := by
    ext T hT
    simp only [smul_apply, Complex.real_smul, smul_eq_mul]
  have hf (s : U) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory (a s).contractedPairs S.toList.length) :
      IsFiniteMeasure (P s S H).variation := by
    have hi := referenceUV_bilinearSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H
    have := referenceUV_withComplexDensity_finiteVariation _ _ hi
    change IsFiniteMeasure (((a s).measure.withDensity ((a s).markedDensity L hL M h n S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a s).positions)).variation
    infer_instance
  have hH (s : U) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees) :
      IsFiniteMeasure (∑ H ∈ history s S, P s S H).variation :=
    restored_sum_finite (history s S) (P s S) (fun H _ => hf s S hS H)
  have hS (s : U) :
      IsFiniteMeasure (∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S, P s S H).variation :=
    restored_sum_finite _ _ (fun S hs => hH s S hs)
  have := restored_sum_finite A _ (fun s _ => hS s)
  rw [referenceUV_torusOrderedBilinearCoefficient_eq_markedTrees L hL v hv χ α M h n j]
  unfold referenceUV_torusRestoredOrderedBilinearCoefficient
  change c • (∑ s ∈ A, ∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S,
    referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H) =
      referenceUV_restoreCoefficient L
        (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
          (∑ s ∈ A, ∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S, P s S H))
  rw [hreal, ← hc, referenceUV_restoreCoefficient_smul L,
    referenceUV_restoreCoefficient_finsetSum L A _ (fun s _ => hS s)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L wickSpanningTrees _ (fun S hs => hH s S hs)]
  refine Finset.sum_congr rfl fun S hs => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L (history s S) _ (fun H _ => hf s S hs H)]
  refine Finset.sum_congr rfl fun H _ => ?_
  exact bilinearRestoredMarkedMeasure_eq_restoreSelected L hL v hv χ M h n s j S hs H

/-- The independently restored family is the signed Haar restoration of
the actual projected pinned family. This is the disintegration used
before integrating the BBF tree edge weights. -/
theorem referenceUV_torusRestoredBilinearCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_restoreCoefficient L
        (referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j) := by
  classical
  let W := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v (χ ∘ t.symm) (α ∘ p.symm) M h n
      ((p.sumCongr t) j)
  let A := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    (p.sign : ℂ) • (W p t).map (fun x => x ∘ p.sumCongr t)
  have hf (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : IsFiniteMeasure (W p t).variation :=
    bilinearOrdered_finiteVariation L hL v _ _ M h n _
  have ha (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : IsFiniteMeasure (A p t).variation := by
    have := hf p t
    unfold A
    infer_instance
  have ht (p : Equiv.Perm (Fin f)) : IsFiniteMeasure (∑ t, A p t).variation :=
    restored_sum_finite _ _ (fun t _ => ha p t)
  have := restored_sum_finite Finset.univ _ (fun p _ => ht p)
  unfold referenceUV_torusRestoredBilinearCoefficient referenceUV_torusBilinearCoefficient referenceUV_symmetrizeBilinearCoefficient
  rw [referenceUV_restoreCoefficient_smul L, referenceUV_restoreCoefficient_finsetSum L _ _ (fun p _ => ht p)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [referenceUV_restoreCoefficient_finsetSum L _ _ (fun t _ => ha p t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have := hf p t
  change _ = referenceUV_restoreCoefficient L (A p t)
  unfold A
  rw [referenceUV_restoreCoefficient_smul L, referenceUV_restoreCoefficient_map_permutations L p t]
  change (p.sign : ℂ) •
    (referenceUV_torusRestoredOrderedBilinearCoefficient L hL v (χ ∘ t.symm) (α ∘ p.symm) M h n
      ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t) = _
  rw [referenceUV_torusRestoredOrderedBilinearCoefficient_eq_restoreCoefficient L hL v hv]

end TiltedIsing.Impl.RG
