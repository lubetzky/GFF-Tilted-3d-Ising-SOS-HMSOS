-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarShell
import all TiltedIsing.Impl.Reference.NativeUVInputC3MarkedExpansion
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.Tactic

/-! # Signed pinning of the restored transported C.3 coefficient -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem bareMarkedDensity_translate
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) (t : ℝ × ℝ) :
    nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H (fun i => x i + t) =
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  have hc : nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
        (A.blackPosition (fun i => x i + t)) (A.whitePosition (fun i => x i + t)) =
      nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
        (A.blackPosition x) (A.whitePosition x) := by
    ext i k
    simp only [nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · have hd : A.blackPosition (fun i => x i + t) i - A.whitePosition (fun i => x i + t) k =
          A.blackPosition x i - A.whitePosition x k := add_sub_add_right_eq_sub _ _ _
      rw [hd]
    · rfl
  change referenceUV_markedDensity A.occurrences id id (A.retainedProbes (fun i => x i + t))
      (nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
        (A.blackPosition (fun i => x i + t)) (A.whitePosition (fun i => x i + t))) A.monomial S H = _
  rw [hc]
  rfl

/-- The actual finite marked BBF density at the new pinned site carries
the image character evaluated on the retained slots, even when some
retained and source slots share the same bare coordinate. -/
theorem nativeUVC3TopBareMarkedDensity_wrapReanchor
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) :
    let u := referenceUV_bareOutputSites s
    nativeUVC3TopBareMarkedDensity L hL v χ s k top h M S H
      (referenceUV_wrapReanchor L (u k) x) =
    referenceUV_liftSign (referenceUV_wrapImages L k (x ∘ u)) *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x := by
  let u := referenceUV_bareOutputSites s
  let y := fun i => x i + -x (u k)
  let a := referenceUV_wrapImages L (u k) x
  have hp : referenceUV_wrapReanchor L (u k) x =
      fun i => y i + referenceUV_imageDisplacement L (a i) := by
    funext i
    exact (referenceUV_wrapReanchor_apply_eq_add_image L (u k) x i).trans
      (by simp only [y, sub_eq_add_neg, a, referenceUV_wrapImages])
  change nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H
    (referenceUV_wrapReanchor L (u k) x) = _
  rw [hp, nativeUVC3TopBareMarkedDensity_add_siteImages, bareMarkedDensity_translate]
  rfl

private theorem wrapReanchor_reanchor {I : Type*} (L : ℝ) [Fact (0 < L)]
    (j k : I) (x : I → ℝ × ℝ) :
    referenceUV_wrapReanchor L k (referenceUV_reanchor j x) =
      referenceUV_wrapReanchor L k x := by
  have h := referenceUV_reanchor_reanchor j k x
  exact congrArg (fun y => referenceUV_squareCellLift L ∘ referenceUV_toSquareTorus L ∘ y) h

private theorem wrapImages_reanchor {I : Type*} (L : ℝ) [Fact (0 < L)]
    (j k : I) (x : I → ℝ × ℝ) :
    referenceUV_wrapImages L k (referenceUV_reanchor j x) = referenceUV_wrapImages L k x := by
  funext i
  unfold referenceUV_wrapImages
  rw [wrapReanchor_reanchor]
  exact congrArg (fun z => referenceUV_liftImageIndex L z (referenceUV_wrapReanchor L k x i))
    (congrFun (referenceUV_reanchor_reanchor j k x) i)

private theorem map_withDensity_of_variation_map
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    (e : X → Y) (he : Measurable e) (hν : μ.map e = ν)
    (hv : μ.variation.map e = ν.variation) (F : Y → ℂ) (hF : Measurable F)
    (hi : ν.Integrable F) :
    ν.withDensity F (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.withDensity (F ∘ e) (ContinuousLinearMap.mul ℝ ℂ)).map e := by
  have hi' : μ.Integrable (F ∘ e) := by
    change Integrable (F ∘ e) μ.variation
    apply (integrable_map_measure hF.stronglyMeasurable.aestronglyMeasurable he.aemeasurable).1
    rw [hv]
    exact hi
  ext A hA
  rw [VectorMeasure.withDensity_apply hi, VectorMeasure.map_apply _ he hA,
    VectorMeasure.withDensity_apply hi', ← hν,
    VectorMeasure.setIntegral_map he hA hF.stronglyMeasurable.aestronglyMeasurable hi']
  rfl

/-- The marked measure on the bare chart pinned at the new output slot
is the change of anchor of the measure pinned at the old slot. -/
theorem nativeUVC3TopBareSelectedMarkedMeasure_wrapReanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let A' := referenceUV_bareSelectedCoefficient L v χ s k
    ((A'.measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s k top h M S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ A'.positions)) =
      referenceUV_wrappedCoefficientReanchor L k
        ((A.measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let A' := referenceUV_bareSelectedCoefficient L v χ s k
  let u := referenceUV_bareOutputSites s
  let P := fun x : ReferenceUVBarePositions r q => x ∘ u
  let e := referenceUV_wrapReanchor L (u k)
  let F := nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H
  let F' := nativeUVC3TopBareMarkedDensity L hL v χ s k top h M S H
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hμ : A.measure.map e = A'.measure ∧ A.measure.variation.map e = A'.measure.variation :=
    referenceUV_barePinnedMeasure_map_wrapReanchor L v hv (u j) (u k)
  have he : Measurable e := referenceUV_wrapReanchor_measurable L (u k)
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hpj := (referenceUV_reanchor_measurable j).comp hP
  have hpk := (referenceUV_reanchor_measurable k).comp hP
  have hF := nativeUVC3TopSelectedMarkedDensity_integrable L hL v hv χ s j top h M S hS H
  have hF' := nativeUVC3TopSelectedMarkedDensity_integrable L hL v hv χ s k top h M S hS H
  have hmF' := (nativeUVC3TopBareMarkedDensity_continuous L hL v χ s k top h M S hS H).measurable
  have hout : (referenceUV_reanchor k ∘ P) ∘ e =
      referenceUV_wrapReanchor L k ∘ (referenceUV_reanchor j ∘ P) := by
    funext x
    simp only [Function.comp_apply, wrapReanchor_reanchor]
    have hzero : e x (u k) = 0 := by
      change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x (u k)-x (u k))) = 0
      rw [sub_self]
      exact referenceUV_squareCellLift_zero L
    funext i
    change e x (u i) - e x (u k) = _
    rw [hzero, sub_zero]
    rfl
  have hd (x : ReferenceUVBarePositions r q) :
      (F' ∘ e) x =
      referenceUV_liftSign (referenceUV_wrapImages L k ((referenceUV_reanchor j ∘ P) x)) * F x := by
    simp only [Function.comp_apply, wrapImages_reanchor]
    exact nativeUVC3TopBareMarkedDensity_wrapReanchor L hL v χ s j k top h M S H x
  change (A'.measure.withDensity F' B).map (referenceUV_reanchor k ∘ P) = _
  rw [map_withDensity_of_variation_map A.measure A'.measure e he hμ.1 hμ.2 F' hmF' hF']
  have heq :
      ((A.measure.withDensity (F' ∘ e) B).map e).map (referenceUV_reanchor k ∘ P) =
        (A.measure.withDensity (F' ∘ e) B).map
          (referenceUV_wrapReanchor L k ∘ (referenceUV_reanchor j ∘ P)) := by
    ext T hT
    rw [VectorMeasure.map_apply _ hpk hT, VectorMeasure.map_apply _ he (hpk hT),
      VectorMeasure.map_apply _ ((referenceUV_wrapReanchor_measurable L k).comp hpj) hT]
    exact congrArg (fun g => (A.measure.withDensity (F' ∘ e) B) (g ⁻¹' T)) hout
  rw [heq]
  exact referenceUV_signedPushforward_of_density_transform L k A.measure F (F' ∘ e) hF _ hpj hd

private theorem fullMarkedDensity_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Integrable (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x)
      (Measure.pi (fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall 0 (L/2)))) := by
  have hcontP : Continuous (referenceUV_barePotentialDensity (r := r) (q := q) L v) := by
    unfold referenceUV_barePotentialDensity
    apply continuous_finsetProd
    intro k _
    have hQ : Continuous (referenceUV_toSquareTorus L) :=
      ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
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
  change Integrable _ full
  rw [← Measure.restrict_eq_self_of_ae_mem hB]
  exact (hcontP.mul (nativeUVC3TopBareMarkedDensity_continuous
    L hL v χ s j top h M S hS H)).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- Restoring and pinning a marked measure on the central cell multiplies
the wrapped pinned pushforward by the area of the torus. -/
theorem nativeUVC3TopFullMarkedMeasure_wrapped_eq_area_smul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j k : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x
    referenceUV_wrappedCoefficientReanchor L k
      (nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H) =
      (L : ℂ)^2 • referenceUV_wrappedCoefficientReanchor L k
        (((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ F).map fun x => x ∘ u) := by
  classical
  intro u F
  let m := referenceUV_bareHaarOnLift L (u j)
  let keep := fun x : ReferenceUVBarePositions r q => x ∘ u
  let Y := (Fin f ⊕ Fin q) → ℝ × ℝ
  let R := nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H
  let A := (m.withDensityᵥ F).map keep
  let W := referenceUV_wrappedCoefficientReanchor L k
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply (u i)
  let full := Measure.pi (fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))
  have hF : Integrable F m :=
    nativeUVC3TopBareMarkedDensity_pinned_integrable L hL v hv χ s j top h M S hS H
  have hFF : Integrable F full := fullMarkedDensity_integrable L hL v hv χ s j top h M S hS H
  have hFull : IsFiniteMeasure (full.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hFF]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (show (∫⁻ x, ‖F x‖ₑ ∂full) < ⊤ from hFF.2)⟩
  have : IsFiniteMeasure R.variation := by
    unfold R nativeUVC3TopFullMarkedMeasure
    infer_instance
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
  have hpbc (x : Y) : ‖(p x : ℂ)‖ ≤ 1 := by simpa using hpb x
  change (∫ᵛ x, (p x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; (full.withDensityᵥ F).map keep]) =
    (L : ℂ)^2 * ∫ᵛ x, (p x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; (m.withDensityᵥ F).map keep]
  rw [referenceUV_pair_projectedDensity full F hFF keep hkeep _ hpc 1 hpbc,
    referenceUV_pair_projectedDensity m F hF keep hkeep _ hpc 1 hpbc]
  simp_rw [hcast]
  let T := fun y : Y => referenceUV_liftSign (referenceUV_wrapImages L k y) *
    (g (referenceUV_wrapReanchor L k y) : ℂ)
  have hT : Measurable T := by
    have hs := (measurable_of_countable (referenceUV_liftSign (f := f) (q := q))).comp
      (referenceUV_wrapImages_measurable L k)
    exact hs.mul (hgc.comp (referenceUV_wrapReanchor_measurable L k))
  have hTb (y : Y) : ‖T y‖ ≤ 1 := by
    simpa only [T, ← hcast y] using hpbc y
  have hInv (z : Y) (t : ℝ × ℝ) (a : Fin f ⊕ Fin q → ℤ × ℤ) :
      T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
        referenceUV_liftSign a * T z := by
    unfold T
    rw [referenceUV_wrapReanchor_add_images,
      referenceUV_wrapSign_add_images_of_even L (referenceUV_bareSelection_even s), mul_assoc]
  exact nativeUVC3TopBareMarkedTest_fullLift_eq_area_mul_pinned L hL v χ s j top h M S H T hInv
    (hFF.bdd_mul (hT.comp hkeep).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hTb (keep x)))

/-- Pinning a restored marked contribution recovers the actual
selected spatial coefficient with the torus-area factor. -/
theorem nativeUVC3TopFullMarkedMeasure_wrapped_eq_selected
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j k : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let a := referenceUV_bareSelectedCoefficient L v χ s k
    referenceUV_wrappedCoefficientReanchor L k
      (nativeUVC3TopFullMarkedMeasure L hL v χ s j top h M S H) =
      (L : ℂ)^2 • ((a.measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s k top h M S H)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ a.positions)) := by
  intro a
  rw [nativeUVC3TopFullMarkedMeasure_wrapped_eq_area_smul_pinned L hL v hv χ s j k top h M S hS H,
    ← nativeUVC3TopSelectedMarkedPushforward_eq_densityPushforward L hL v hv χ s j top h M S hS H]
  congr 1
  exact (nativeUVC3TopBareSelectedMarkedMeasure_wrapReanchor L hL v hv χ s j k top h M S hS H).symm

/-- The restored ordered coefficient agrees with the actual pinned
ordered coefficient, with the exact torus-area normalization. -/
theorem nativeUVC3TopFullOrderedCoefficient_wrapped_eq_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_wrappedCoefficientReanchor L k
      (nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ α j) =
      (L : ℂ)^2 • nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M χ α k := by
  rw [nativeUVC3TopOrderedCoefficient_eq_markedTrees L hL v hv top h M χ α k]
  unfold nativeUVC3TopFullOrderedCoefficient
  rw [referenceUV_wrappedCoefficientReanchor_smul, smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S hS => ?_
  exact Finset.sum_congr rfl fun H _ =>
    nativeUVC3TopFullMarkedMeasure_wrapped_eq_selected L hL v hv χ s j k top h M S hS H

/-- The projected restored and pinned families differ by exactly the
common Haar translation. The fermion signs commute with this projection. -/
theorem nativeUVC3TopFullCoefficient_wrapped_eq_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_wrappedCoefficientReanchor L k
      (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j) =
      (L : ℂ)^2 • referenceUV_symmetrizeCoefficient (nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M) χ α k := by
  unfold nativeUVC3TopFullCoefficient referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  rw [smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations,
    nativeUVC3TopFullOrderedCoefficient_wrapped_eq_pinned L hL v hv]
  rw [VectorMeasure.map_smul, smul_comm]

/-- The transported positive-source scalar shell identity holds on the
pinned coefficient, with the restored Haar area divided out. -/
theorem nativeUVC3TopCoefficient_eq_pinnedScalarShellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (w : ℝ) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (top : NativeUVC3TopDilation) (h k M : ℕ)
    (hh : h ≤ M+1) (hk : k ≤ M+1)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (hu : u.card = 0)
    (j : Fin u.card ⊕ Fin q) (α : Fin u.card → Bool × Bool) :
    nativeUVC3TopCoefficient L w hL hw top h M r χ α j =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h k
          (nativeUVTorusPotential L w hL hw) χ u α) := by
  rw [← nativeUVC3TopFullCoefficient_eq_scalarShellContraction L hL top M h k (by exact_mod_cast hh) (by exact_mod_cast hk) _ hv χ u hu j α,
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL _ hv χ α,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_smul]
  rfl

end TiltedIsing.Impl.Reference
