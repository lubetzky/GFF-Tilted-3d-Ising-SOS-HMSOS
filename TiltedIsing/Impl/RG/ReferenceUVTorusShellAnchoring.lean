-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIdentity
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusFormalRestoredReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceTests
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # Testing the shell equality in pinned relative coordinates -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Pinning either side of the shell identity uses the same sign
and gives the same output measure on the relative square. -/
theorem referenceUV_torusRestoredCoefficient_wrapped_eq_shellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (j k : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool) :
    referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h (s+n) j) =
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusConnectedShellContraction (r := r) L hL M h s n v χ u α) :=
  congrArg (referenceUV_wrappedCoefficientReanchor L k)
    (referenceUV_torusRestoredCoefficient_eq_shellContraction L hL M h s n hM v hv χ u j α)

/-- A bounded test on pinned relative coordinates may be arbitrary.
Pulling it back with the chart sign gives the required character,
so pairing a restored marked measure contributes exactly the area
factor times the pinned signed integral. -/
theorem referenceUV_restoredMarkedMeasure_pair_wrapped_eq_area_mul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hg : Measurable g)
    (K : ℝ) (hK : ∀ y, ‖g y‖ ≤ K) :
    let T := fun y => referenceUV_liftSign (referenceUV_wrapImages L k y) *
      g (referenceUV_wrapReanchor L k y)
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H]) =
      (L : ℂ)^2 * ∫ x, T (x ∘ u) * (P x * D x) ∂referenceUV_bareHaarOnLift L (u j) := by
  intro T u P D
  have hsign : Measurable (fun y => referenceUV_liftSign (referenceUV_wrapImages L k y)) := by
    let sign := fun a : (Fin f ⊕ Fin q) → ℤ × ℤ => referenceUV_liftSign a
    exact (measurable_of_countable sign).comp (referenceUV_wrapImages_measurable L k)
  have hT : Measurable T := hsign.mul (hg.comp (referenceUV_wrapReanchor_measurable L k))
  have hb (y) : ‖T y‖ ≤ K := by
    have hs : ‖referenceUV_liftSign (referenceUV_wrapImages L k y)‖ = 1 := by
      simpa using congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages L k y))
    change ‖referenceUV_liftSign (referenceUV_wrapImages L k y) * g (referenceUV_wrapReanchor L k y)‖ ≤ K
    rw [norm_mul, hs, one_mul]
    exact hK _
  have hInv (z : (Fin f ⊕ Fin q) → ℝ × ℝ) (t : ℝ × ℝ) (a : Fin f ⊕ Fin q → ℤ × ℤ) :
      T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
        referenceUV_liftSign a * T z := by
    unfold T
    rw [referenceUV_wrapReanchor_add_images,
      referenceUV_wrapSign_add_images_of_even L (referenceUV_bareSelection_even s), mul_assoc]
  exact referenceUV_restoredMarkedMeasure_pair_eq_area_mul_pinned
    L hL v hv χ M h n s j S hS H T hT K hb hInv

private theorem pinnedHaar_integrable_continuous {r q : ℕ} (L : ℝ) (hL : 0 < L)
    (a : Fin (2*r+q)) (G : ReferenceUVBarePositions r q → ℂ) (hG : Continuous G) :
    Integrable G (referenceUV_bareHaarOnLift L a) := by
  let m := referenceUV_bareHaarOnLift L a
  let K : Set (ReferenceUVBarePositions r q) :=
    Set.univ.pi (fun _ => Metric.closedBall 0 (L/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let m₀ (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = a then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have hm (i : Fin (2*r+q)) : IsFiniteMeasure (m₀ i) := by
    unfold m₀
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have : IsFiniteMeasure m := by
    change IsFiniteMeasure (Measure.pi m₀)
    infer_instance
  have hi (i : Fin (2*r+q)) : ∀ᵐ x ∂m₀ i, x ∈ Metric.closedBall (0 : ℝ × ℝ) (L/2) := by
    unfold m₀
    split_ifs
    · rw [ae_dirac_eq]
      exact Metric.mem_closedBall_self (by positivity)
    · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
  have ha : ∀ᵐ x ∂m, x ∈ K := by
    change ∀ᵐ x ∂Measure.pi m₀, x ∈ K
    filter_upwards [Filter.eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
      with x hx
    exact fun i _ => hx i
  change Integrable G m
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hG.continuousOn.integrableOn_compact hK

private theorem barePotential_continuous {r q : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    Continuous (referenceUV_barePotentialDensity (r := r) (q := q) L v) := by
  unfold referenceUV_barePotentialDensity
  apply continuous_finsetProd
  intro i _
  apply hv.comp
  apply (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
  exact (continuous_apply _).sub (continuous_apply _)

/-- Restoring and pinning a marked measure on the central cell multiplies
the wrapped pinned pushforward by the area of the torus. -/
theorem referenceUV_restoredMarkedMeasure_wrapped_eq_area_smul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H) =
      (L : ℂ)^2 • referenceUV_wrappedCoefficientReanchor L k
        (((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ F).map fun x => x ∘ u) := by
  classical
  intro u F
  let m := referenceUV_bareHaarOnLift L (u j)
  let keep := fun x : ReferenceUVBarePositions r q => x ∘ u
  let Y := (Fin f ⊕ Fin q) → ℝ × ℝ
  let R := referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H
  let A := (m.withDensityᵥ F).map keep
  let W := referenceUV_wrappedCoefficientReanchor L k
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hF : Integrable F m :=
    pinnedHaar_integrable_continuous L hL (u j) F
      ((barePotential_continuous L v hv).mul
        (referenceUV_bareSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H))
  have : IsFiniteMeasure R.variation :=
    referenceUV_restoredMarkedMeasure_finiteVariation L hL v hv χ M h n s j S hS H
  have : IsFiniteMeasure (m.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (show (∫⁻ x, ‖F x‖ₑ ∂m) < ⊤ from hF.2)⟩
  have : IsFiniteMeasure A.variation := by
    unfold A
    infer_instance
  change W R = (L : ℂ)^2 • W A
  ext E hE
  let g : Y → ℝ := E.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hE
  have hb (y : Y) : ‖g y‖ ≤ 1 := by by_cases hy : y ∈ E <;> simp [g, hy]
  let b := g ∘ referenceUV_wrapReanchor L k
  let U := referenceUV_positiveWrap L k
  let p := U.piecewise b (-b)
  have hp : Measurable p := (hg.comp (referenceUV_wrapReanchor_measurable L k)).piecewise
    (referenceUV_positiveWrap_measurable L k) (hg.comp (referenceUV_wrapReanchor_measurable L k)).neg
  have hpb (x : Y) : ‖p x‖ ≤ 1 := by
    by_cases hx : x ∈ U <;> simpa [p, hx, b] using hb (referenceUV_wrapReanchor L k x)
  have hcast (x : Y) : (p x : ℂ) =
      referenceUV_liftSign (referenceUV_wrapImages L k x) * (g (referenceUV_wrapReanchor L k x) : ℂ) := by
    by_cases hx : x ∈ U
    · have hs : referenceUV_liftSign (referenceUV_wrapImages L k x) = 1 := hx
      simp [p, hx, b, hs]
    · have hs : referenceUV_liftSign (referenceUV_wrapImages L k x) = -1 :=
        (referenceUV_wrapSign_one_or_neg_one _).resolve_left hx
      simp [p, hx, b, hs]
  have hpair (τ : VectorMeasure Y ℂ) [IsFiniteMeasure τ.variation] :
      (W τ) E = ∫ᵛ x, (p x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
    have : IsFiniteMeasure (W τ).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L k τ)
    rw [referenceUV_pair_ofReal τ p (Integrable.of_bound hp.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hpb))]
    rw [← referenceUV_wrappedCoefficientReanchor_pair L k τ g hg 1 hb]
    change _ = ∫ᵛ x, E.indicator (fun _ => (1 : ℝ)) x ∂•(W τ)
    rw [VectorMeasure.integral_indicator_const]
    · simp
    · exact hE
  rw [smul_apply, hpair R, hpair A]
  have hgc : Measurable (fun x => (g x : ℂ)) := Complex.continuous_ofReal.measurable.comp hg
  have hpc : Measurable (fun x => (p x : ℂ)) := Complex.continuous_ofReal.measurable.comp hp
  have hbc (x : Y) : ‖(g x : ℂ)‖ ≤ 1 := by simpa using hb x
  have hpbc (x : Y) : ‖(p x : ℂ)‖ ≤ 1 := by simpa using hpb x
  rw [referenceUV_pair_projectedDensity m F hF keep hkeep _ hpc 1 hpbc]
  simp_rw [hcast]
  exact referenceUV_restoredMarkedMeasure_pair_wrapped_eq_area_mul_pinned
    L hL v hv χ M h n s j k S hS H _ hgc 1 hbc

/-- The potential-weighted marked density is integrable on the actual
pinned bare Haar chart. -/
theorem referenceUV_bareMarkedDensity_pinned_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Integrable (fun x => referenceUV_barePotentialDensity L v x *
      (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x)
      (referenceUV_bareHaarOnLift L (referenceUV_bareOutputSites s j)) :=
  pinnedHaar_integrable_continuous L hL _ _
    ((barePotential_continuous L v hv).mul
      (referenceUV_bareSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H))

/-- The pinned selected output has the product Bochner density on the
bare Haar chart. The surviving anchor is already zero on that chart. -/
theorem referenceUV_selectedMarkedPushforward_eq_densityPushforward
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let a₀ := referenceUV_bareSelectedCoefficient L v χ s j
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
  have hD := referenceUV_bareSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H
  have hI := referenceUV_bareSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H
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

/-- Pinning a restored marked contribution recovers the actual
selected spatial coefficient with the torus-area factor. -/
theorem referenceUV_restoredMarkedMeasure_wrapped_eq_selected
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let a := referenceUV_bareSelectedCoefficient L v χ s k
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H) =
      (L : ℂ)^2 • ((a.measure.withDensity (a.markedDensity L hL M h n S H)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ a.positions)) := by
  intro a
  rw [referenceUV_restoredMarkedMeasure_wrapped_eq_area_smul_pinned L hL v hv χ M h n s j k S hS H,
    ← referenceUV_selectedMarkedPushforward_eq_densityPushforward L hL v hv χ M h n s j S hS H]
  congr 1
  exact (referenceUV_bareSelectedMarkedMeasure_wrapReanchor L hL v hv χ s j k M h n S hS H).symm

/-- The restored ordered coefficient agrees with the actual pinned
ordered coefficient, with the exact torus-area normalization. -/
theorem referenceUV_torusRestoredOrderedCoefficient_wrapped_eq_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ α M h n j) =
      (L : ℂ)^2 • referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n k := by
  rw [referenceUV_torusOrderedCoefficient_eq_markedTrees L hL v hv χ α M h n k]
  unfold referenceUV_torusRestoredOrderedCoefficient
  let c := ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹
  have hcast : (c : ℂ) = ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ := by
    simp [c]
  have hreal (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) : c • μ = (c : ℂ) • μ := by
    ext T hT
    simp only [smul_apply, Complex.real_smul, smul_eq_mul]
  rw [show ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹ = c from rfl, hreal, ← hcast,
    referenceUV_wrappedCoefficientReanchor_smul, smul_comm ((L : ℂ)^2) (c : ℂ)]
  congr 1
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S hS => ?_
  exact Finset.sum_congr rfl fun H _ =>
    referenceUV_restoredMarkedMeasure_wrapped_eq_selected L hL v hv χ M h n s j k S hS H

/-- The projected restored and pinned families differ by exactly the
common Haar translation. The fermion signs commute with this projection. -/
theorem referenceUV_torusRestoredCoefficient_wrapped_eq_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j) =
      (L : ℂ)^2 • referenceUV_torusCoefficient (r := r) L hL v χ α M h n k := by
  unfold referenceUV_torusRestoredCoefficient referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  rw [smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations,
    referenceUV_torusRestoredOrderedCoefficient_wrapped_eq_pinned L hL v hv]
  rw [VectorMeasure.map_smul, smul_comm]

/-- The pinned shell identity, with the restored Haar translation
divided out on the exact measure of the assembled contraction. -/
theorem referenceUV_torusCoefficient_eq_pinnedShellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (k : Fin u.card ⊕ Fin q)
    (α : Fin u.card → Bool × Bool) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h (s+n) k =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusConnectedShellContraction (r := r) L hL M h s n v χ u α) := by
  rw [← referenceUV_torusRestoredCoefficient_wrapped_eq_shellContraction
    L hL M h s n hM v hv χ u k k α,
    referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v hv,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_smul]

end TiltedIsing.Impl.RG
