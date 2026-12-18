-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareRestoration
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import Mathlib.Tactic

/-! # The restored finite Appendix C.3 coefficient measures -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The unpinned measure of one selected C.3 marked density, before
summing over the retained-leg selections or the BBF histories. -/
noncomputable def nativeUVC3FullMarkedMeasure
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((Measure.pi (fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall 0 (L/2)))).withDensityᵥ
    (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3BareMarkedDensity L hL v χ s j h M S H x)).map
      (fun x => x ∘ referenceUV_bareOutputSites s)

/-- Restoring the Haar translation and the outgoing character recovers
the direct full-cell pushforward of the signed mark, with the same
collision mass. -/
theorem nativeUVC3FullMarkedMeasure_eq_signedRestoration
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3BareMarkedDensity L hL v χ s j h M S H x
    let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (u j))
    nativeUVC3FullMarkedMeasure L hL v χ s j h M S H =
      (m.withDensityᵥ (fun p =>
        referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * F p.2)).map
          (fun p => referenceUV_restoreLift L p ∘ u) := by
  intro u F m
  let keep := fun x : ReferenceUVBarePositions r q => x ∘ u
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hF (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      F (referenceUV_restoreLift L p) =
        referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * F p.2 := by
    dsimp only [F]
    rw [referenceUV_barePotentialDensity_restoreLift, nativeUVC3BareMarkedDensity_restoreLift]
    exact mul_left_comm _ _ _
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
  have hFi : Integrable F full := by
    rw [← Measure.restrict_eq_self_of_ae_mem hB]
    exact (hcontP.mul (nativeUVC3BareMarkedDensity_continuous
      L hL v χ s j h M S hS H)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have restore {n : ℕ} (a : Fin n)
      (π : (Fin n → ℝ × ℝ) → ((Fin f ⊕ Fin q) → ℝ × ℝ)) (hπ : Measurable π)
      (G : (Fin n → ℝ × ℝ) → ℂ)
      (hG : Integrable G (Measure.pi fun _ : Fin n => μ)) :
      let p := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L a)
      (p.withDensityᵥ (G ∘ referenceUV_restoreLift L)).map (π ∘ referenceUV_restoreLift L) =
        ((Measure.pi fun _ : Fin n => μ).withDensityᵥ G).map π := by
    cases n with
    | zero => exact Fin.elim0 a
    | succ n => exact referenceUV_restoreLift_weightedPushforward L a π hπ G hG
  have hh := restore (u j) keep hkeep F hFi
  simp_rw [Function.comp_def, hF] at hh
  exact hh.symm

private theorem liftSign_mul_self {f q : ℕ} (a : Fin f ⊕ Fin q → ℤ × ℤ) :
    referenceUV_liftSign a * referenceUV_liftSign a = 1 := by
  rw [referenceUV_liftSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  simpa [pow_two] using referenceUV_imageSign_sq (a (Sum.inl i))

/-- A traced product of phases with the character can be paired on
the full common lift or on the pinned chart. The covariance supplies
exactly the same character, so the tested density is invariant. -/
theorem nativeUVC3BareMarkedTest_fullLift_eq_area_mul_pinned
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hT : ∀ z t a, T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T z) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := nativeUVC3BareMarkedDensity L hL v χ s j h M S H
    let F := fun x => T (x ∘ u) * (P x * D x)
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    Integrable F full →
      (∫ x, F x ∂full) = (L : ℂ)^2 * ∫ x, F x ∂referenceUV_bareHaarOnLift L (u j) := by
  dsimp only
  intro hF
  let u := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := nativeUVC3BareMarkedDensity L hL v χ s j h M S H
  let F := fun x => T (x ∘ u) * (P x * D x)
  have hInv (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      F (referenceUV_restoreLift L p) = F p.2 := by
    let a := referenceUV_restoreLiftImages L p ∘ u
    have hP : P (referenceUV_restoreLift L p) = P p.2 :=
      referenceUV_barePotentialDensity_restoreLift L v p
    have hD : D (referenceUV_restoreLift L p) = referenceUV_liftSign a * D p.2 :=
      nativeUVC3BareMarkedDensity_restoreLift L hL v χ s j h M S H p
    have ht : T (referenceUV_restoreLift L p ∘ u) = referenceUV_liftSign a * T (p.2 ∘ u) := by
      rw [show referenceUV_restoreLift L p ∘ u =
        fun i => (p.2 ∘ u) i + referenceUV_squareCellLift L p.1 +
          referenceUV_imageDisplacement L (a i) from
        funext fun i => referenceUV_restoreLift_apply_eq_add_image L p (u i)]
      exact hT _ _ _
    change T (referenceUV_restoreLift L p ∘ u) *
      (P (referenceUV_restoreLift L p) * D (referenceUV_restoreLift L p)) = _
    rw [hP, hD, ht]
    calc
      _ = (referenceUV_liftSign a * referenceUV_liftSign a) * F p.2 := by dsimp [F]; ring
      _ = _ := by rw [liftSign_mul_self, one_mul]
  exact referenceUV_integral_fullLift_eq_area_mul_pinned_of_invariant L (u j) F hF hInv

/-- The direct full-cell pushforward is independent of the site used
to pin the corresponding bare coefficient. -/
theorem nativeUVC3FullMarkedMeasure_anchor_eq
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    nativeUVC3FullMarkedMeasure L hL v χ s j h M S H =
      nativeUVC3FullMarkedMeasure L hL v χ s k h M S H := rfl

private theorem haarCoefficient_variation (L : ℝ) [Fact (0 < L)] :
    (referenceUV_haarCoefficient L).variation = volume := by
  rw [referenceUV_haarCoefficient, Measure.variation_withDensityᵥ (integrable_const _)]
  simp

private theorem liftRestorationSign_measurable {f q : ℕ} (L : ℝ) [Fact (0 < L)] :
    Measurable (fun p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin q) → ℝ × ℝ) =>
      referenceUV_liftSign (referenceUV_restoreLiftImages L p)) := by
  have hs : Measurable (referenceUV_liftSign (f := f) (q := q)) := measurable_of_countable _
  exact hs.comp (referenceUV_restoreLiftImages_measurable L)

private theorem product_map_right
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (p : Y → Z) (hp : Measurable p) :
    μ.prod (ν.map p) (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).map (Prod.map id p) := by
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A C hA hC
  rw [VectorMeasure.map_apply _ (measurable_id.prodMap hp) (hA.prod hC)]
  change (μ.prod ν _ (A ×ˢ (p ⁻¹' C))) = _
  rw [VectorMeasure.prod_apply, VectorMeasure.map_apply _ hp hC]

/-- The full-cell mark is the signed Haar restoration used by the C.3
block contraction, applied to its relative pinned density pushforward. -/
theorem nativeUVC3FullMarkedMeasure_eq_restoreCoefficient_of_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (hF : Integrable (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3BareMarkedDensity L hL v χ s j h M S H x)
      (referenceUV_bareHaarOnLift L (referenceUV_bareOutputSites s j))) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3BareMarkedDensity L hL v χ s j h M S H x
    nativeUVC3FullMarkedMeasure L hL v χ s j h M S H =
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
  rw [nativeUVC3FullMarkedMeasure_eq_signedRestoration L hL v hv χ s j h M S hS H]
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

end TiltedIsing.Impl.Reference
