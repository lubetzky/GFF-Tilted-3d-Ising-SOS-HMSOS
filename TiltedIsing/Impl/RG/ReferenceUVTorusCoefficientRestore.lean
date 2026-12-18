-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
public import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # Restoring the common Haar translation of a coefficient measure -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Haar measure viewed as a complex measure with constant density one. -/
@[expose] noncomputable def referenceUV_haarCoefficient (L : ℝ) [Fact (0 < L)] :
    VectorMeasure (ReferenceUVSquareTorus L) ℂ :=
  (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ (fun _ => 1)

private theorem haarCoefficient_variation (L : ℝ) [Fact (0 < L)] :
    (referenceUV_haarCoefficient L).variation = volume := by
  rw [referenceUV_haarCoefficient, Measure.variation_withDensityᵥ (integrable_const _)]
  simp

@[expose] noncomputable def referenceUV_restoreCoefficient
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  let B := ContinuousLinearMap.mul ℝ ℂ
  let sign := fun p => referenceUV_liftSign (referenceUV_restoreLiftImages L p)
  (((referenceUV_haarCoefficient L).prod μ B).withDensity sign B).map (referenceUV_restoreLift L)

private theorem liftRestorationSign_measurable {f q : ℕ} (L : ℝ) [Fact (0 < L)] :
    Measurable (fun p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin q) → ℝ × ℝ) =>
      referenceUV_liftSign (referenceUV_restoreLiftImages L p)) := by
  have hs : Measurable (referenceUV_liftSign (f := f) (q := q)) := measurable_of_countable _
  exact hs.comp (referenceUV_restoreLiftImages_measurable L)

/-- The signed restoration is bounded in variation by independent
Haar translation of the absolute coefficient measure. -/
theorem referenceUV_restoreCoefficient_variation_le
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    (referenceUV_restoreCoefficient L μ).variation ≤
      ((volume : Measure (ReferenceUVSquareTorus L)).prod μ.variation).map
        (referenceUV_restoreLift L) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let τ := (referenceUV_haarCoefficient L).prod μ B
  let s := fun (p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin q) → ℝ × ℝ)) =>
    referenceUV_liftSign (referenceUV_restoreLiftImages L p)
  have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by rw [haarCoefficient_variation]; infer_instance
  have : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  have hs : τ.Integrable s :=
    Integrable.of_bound (liftRestorationSign_measurable L).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        apply le_of_eq
        simpa using congrArg ENNReal.toReal
          (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L p)))
  have hvar : (τ.withDensity s B).variation = τ.variation := by
    rw [VectorMeasure.variation_withDensity hs (by intro a b; simp [B, nnnorm_mul]),
      VectorMeasure.variation_transpose_eq τ B (by intro a b; simp [B, nnnorm_mul])]
    simp only [s, referenceUV_liftSign_enorm]
    exact withDensity_one
  have hn : ‖B‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hprod : τ.variation ≤ (volume : Measure (ReferenceUVSquareTorus L)).prod μ.variation := by
    refine VectorMeasure.variation_prod_le.trans ?_
    rw [haarCoefficient_variation]
    intro S
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' hn
  change ((τ.withDensity s B).map (referenceUV_restoreLift L)).variation ≤ _
  refine VectorMeasure.variation_map_le.trans ?_
  rw [hvar]
  exact Measure.map_mono hprod (referenceUV_restoreLift_measurable L)

private theorem restoreCoefficient_eq_signed
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let τ := (referenceUV_haarCoefficient L).prod μ B
    let A := {p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin q) → ℝ × ℝ) |
      referenceUV_liftSign (referenceUV_restoreLiftImages L p) = 1}
    referenceUV_restoreCoefficient L μ =
      (τ.restrict A - τ.restrict Aᶜ).map (referenceUV_restoreLift L) := by
  intro B τ A
  let s := fun (p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin q) → ℝ × ℝ)) =>
    referenceUV_liftSign (referenceUV_restoreLiftImages L p)
  have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by
    rw [haarCoefficient_variation]
    infer_instance
  have : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  have hA : MeasurableSet A := liftRestorationSign_measurable L (measurableSet_singleton 1)
  have hs : τ.Integrable s :=
    Integrable.of_bound (liftRestorationSign_measurable L).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        apply le_of_eq
        simpa using congrArg ENNReal.toReal
          (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L p)))
  change (τ.withDensity s B).map _ = _
  congr 1
  ext E hE
  rw [VectorMeasure.withDensity_apply hs, sub_apply, VectorMeasure.restrict_apply _ hA hE,
    VectorMeasure.restrict_apply _ hA.compl hE, ← VectorMeasure.setIntegral_inter_add_sdiff hE hA hs.restrict]
  have h₁ : Set.EqOn s (fun _ => (1 : ℂ)) (E ∩ A) := fun x hx => hx.2
  have h₂ : Set.EqOn s (fun _ => (-1 : ℂ)) (E \ A) := fun x hx =>
    (referenceUV_wrapSign_one_or_neg_one _).resolve_left hx.2
  rw [VectorMeasure.setIntegral_congr_fun h₁, VectorMeasure.setIntegral_congr_fun h₂]
  simp only [VectorMeasure.setIntegral_const, B, ContinuousLinearMap.mul_apply',
    one_mul, neg_mul, sub_eq_add_neg, Set.sdiff_eq]

/-- Haar restoration commutes with addition of finite coefficient measures. -/
theorem referenceUV_restoreCoefficient_add {f q : ℕ}
    (L : ℝ) [Fact (0 < L)]
    (μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    referenceUV_restoreCoefficient L (μ+ν) =
      referenceUV_restoreCoefficient L μ + referenceUV_restoreCoefficient L ν := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hprod : (referenceUV_haarCoefficient L).prod (μ+ν) B =
      (referenceUV_haarCoefficient L).prod μ B + (referenceUV_haarCoefficient L).prod ν B := by
    have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by
      rw [haarCoefficient_variation]
      infer_instance
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro A C hA hC
    simp only [add_apply, VectorMeasure.prod_apply, map_add]
  have : IsFiniteMeasure (μ+ν).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  rw [restoreCoefficient_eq_signed L (μ+ν), restoreCoefficient_eq_signed L μ,
    restoreCoefficient_eq_signed L ν, hprod]
  simp only [VectorMeasure.restrict_add, ← VectorMeasure.mapGm_apply, map_sub, map_add]
  abel

/-- The complex coefficient normalization commutes with Haar restoration. -/
theorem referenceUV_restoreCoefficient_smul {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (a : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    referenceUV_restoreCoefficient L (a • μ) = a • referenceUV_restoreCoefficient L μ := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hprod : (referenceUV_haarCoefficient L).prod (a • μ) B =
      a • (referenceUV_haarCoefficient L).prod μ B := by
    have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by
      rw [haarCoefficient_variation]
      infer_instance
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro S T hS hT
    simp only [smul_apply, VectorMeasure.prod_apply, B,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
    ring
  rw [restoreCoefficient_eq_signed L (a • μ), restoreCoefficient_eq_signed L μ, hprod]
  simp only [VectorMeasure.restrict_smul, ← smul_sub, VectorMeasure.map_smul, B]

/-- Haar restoration commutes with finite sums of actual coefficient terms. -/
theorem referenceUV_restoreCoefficient_finsetSum {f q : ℕ} {I : Type*}
    (L : ℝ) [Fact (0 < L)] (S : Finset I)
    (μ : I → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hμ : ∀ i ∈ S, IsFiniteMeasure (μ i).variation) :
    referenceUV_restoreCoefficient L (∑ i ∈ S, μ i) =
      ∑ i ∈ S, referenceUV_restoreCoefficient L (μ i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : IsFiniteMeasure (0 : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ).variation := by
      rw [VectorMeasure.variation_zero]
      infer_instance
    simpa using referenceUV_restoreCoefficient_smul L 0
      (0 : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
  | insert i S hi ih =>
    have hS : ∀ j ∈ S, IsFiniteMeasure (μ j).variation :=
      fun j hj => hμ j (Finset.mem_insert_of_mem hj)
    have : IsFiniteMeasure (μ i).variation := hμ i (Finset.mem_insert_self i S)
    have : IsFiniteMeasure (∑ j ∈ S, μ j).variation := by
      have : IsFiniteMeasure (∑ j ∈ S, (μ j).variation) := by
        constructor
        rw [Measure.finsetSum_apply]
        exact ENNReal.sum_lt_top.mpr (fun j hj => (hS j hj).measure_univ_lt_top)
      exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le S μ)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, referenceUV_restoreCoefficient_add L, ih hS]

/-- Pull a complex density back through a pushforward of a finite
variation measure. Boundedness supplies both integrability conditions. -/
theorem referenceUV_map_withDensity_pullback
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (p : X → Y) (hp : Measurable p) (F : Y → ℂ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ y, ‖F y‖ ≤ C) :
    (μ.map p).withDensity F (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.withDensity (F ∘ p) (ContinuousLinearMap.mul ℝ ℂ)).map p := by
  have hV : (μ.map p).Integrable F := Integrable.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)
  have hU : μ.Integrable (F ∘ p) := Integrable.of_bound (hF.comp hp).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC (p x))
  ext E hE
  rw [VectorMeasure.withDensity_apply hV, VectorMeasure.map_apply _ hp hE,
    VectorMeasure.withDensity_apply hU,
    VectorMeasure.setIntegral_map hp hE hF.aestronglyMeasurable hU]
  rfl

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

/-- Signed Haar restoration commutes with permuting either kind of slot. -/
theorem referenceUV_restoreCoefficient_map_permutations {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    referenceUV_restoreCoefficient L (μ.map (fun x => x ∘ p.sumCongr t)) =
      (referenceUV_restoreCoefficient L μ).map (fun x => x ∘ p.sumCongr t) := by
  let Y := (Fin f ⊕ Fin q) → ℝ × ℝ
  let T := ReferenceUVSquareTorus L
  let F := fun (x : Y) => x ∘ p.sumCongr t
  let G := Prod.map (id : T → T) F
  let B := ContinuousLinearMap.mul ℝ ℂ
  let τ := (referenceUV_haarCoefficient L).prod μ B
  let S := fun (x : T × Y) => referenceUV_liftSign (referenceUV_restoreLiftImages L x)
  let R := referenceUV_restoreLift (I := Fin f ⊕ Fin q) L
  have hF : Measurable F := Measurable.of_eval fun i => measurable_pi_apply _
  have hG : Measurable G := measurable_id.prodMap hF
  have hR : Measurable R := referenceUV_restoreLift_measurable L
  have hS : Measurable S := liftRestorationSign_measurable L
  have h1 (x : T × Y) : ‖S x‖ ≤ 1 := by
    apply le_of_eq
    simpa using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L x))
  have hs : S ∘ G = S := by
    funext x
    change (∏ i : Fin f, referenceDensityTorusImageSign (referenceUV_restoreLiftImages L x (.inl (p i)))) =
      ∏ i : Fin f, referenceDensityTorusImageSign (referenceUV_restoreLiftImages L x (.inl i))
    exact Fintype.prod_equiv p _ _ (fun _ => rfl)
  have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by
    rw [haarCoefficient_variation]
    infer_instance
  have : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  change (((referenceUV_haarCoefficient L).prod (μ.map F) B).withDensity S B).map R =
    ((τ.withDensity S B).map R).map F
  rw [product_map_right _ _ F hF, referenceUV_map_withDensity_pullback τ G hG S hS 1 h1, hs]
  ext A hA
  rw [VectorMeasure.map_apply _ hR hA, VectorMeasure.map_apply _ hG (hR hA),
    VectorMeasure.map_apply _ hF hA, VectorMeasure.map_apply _ hR (hF hA)]
  rfl

/-- Restoring an unwrapped selected coefficient measure uses the same
Haar translation as the restored mark defined on the bare positions. -/
theorem referenceUV_restoredMarkedMeasure_eq_restoreDensity
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (hF : Integrable (fun x => referenceUV_barePotentialDensity L v x *
      (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x)
      (referenceUV_bareHaarOnLift L (referenceUV_bareOutputSites s j))) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x
    referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H =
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

private theorem finiteVariation_sum {Y A : Type*} [MeasurableSpace Y]
    (S : Finset A) (μ : A → VectorMeasure Y ℂ)
    (hμ : ∀ a ∈ S, IsFiniteMeasure (μ a).variation) :
    IsFiniteMeasure (∑ a ∈ S, μ a).variation := by
  have : IsFiniteMeasure (∑ a ∈ S, (μ a).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun a ha => (hμ a ha).measure_univ_lt_top
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le S μ)

/-- Restore the whole ordered coefficient after summing the signed
marks. The input is the actual pinned coefficient in the chosen frame. -/
theorem referenceUV_torusRestoredOrderedCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_restoreCoefficient L
        (referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n j) := by
  classical
  let U := {s // s ∈ referenceUV_bareSelections r q f}
  let A := Finset.univ.filter (fun s : U => referenceUV_bareRetainedWord χ s = α)
  let a := fun s : U => referenceUV_bareSelectedCoefficient L v χ s j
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
    have hi := referenceUV_bareSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H
    have := referenceUV_withComplexDensity_finiteVariation _ _ hi
    change IsFiniteMeasure (((a s).measure.withDensity ((a s).markedDensity L hL M h n S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a s).positions)).variation
    infer_instance
  have hH (s : U) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees) :
      IsFiniteMeasure (∑ H ∈ history s S, P s S H).variation :=
    finiteVariation_sum (history s S) (P s S) (fun H _ => hf s S hS H)
  have hS (s : U) :
      IsFiniteMeasure (∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S, P s S H).variation :=
    finiteVariation_sum _ _ (fun S hs => hH s S hs)
  have := finiteVariation_sum A _ (fun s _ => hS s)
  rw [referenceUV_torusOrderedCoefficient_eq_markedTrees L hL v hv χ α M h n j]
  unfold referenceUV_torusRestoredOrderedCoefficient
  change c • (∑ s ∈ A, ∑ S ∈ wickSpanningTrees, ∑ H ∈ history s S,
    referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H) =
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
  unfold P a
  rw [referenceUV_selectedMarkedPushforward_eq_densityPushforward L hL v hv χ M h n s j S hs H]
  exact referenceUV_restoredMarkedMeasure_eq_restoreDensity L hL v χ M h n s j S H
    (referenceUV_bareMarkedDensity_pinned_integrable L hL v hv χ M h n s j S hs H)

/-- The independently restored family is the signed Haar restoration of
the actual projected pinned family. This is the disintegration used
before integrating the BBF tree edge weights. -/
theorem referenceUV_torusRestoredCoefficient_eq_restoreCoefficient
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_restoreCoefficient L
        (referenceUV_torusCoefficient (r := r) L hL v χ α M h n j) := by
  classical
  let W := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    referenceUV_torusOrderedCoefficient (r := r) L hL v (χ ∘ t.symm) (α ∘ p.symm) M h n
      ((p.sumCongr t) j)
  let A := fun (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) =>
    (p.sign : ℂ) • (W p t).map (fun x => x ∘ p.sumCongr t)
  have hf (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : IsFiniteMeasure (W p t).variation :=
    referenceUV_torusOrderedCoefficient_finiteVariation L hL v _ _ M h n _
  have ha (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : IsFiniteMeasure (A p t).variation := by
    have := hf p t
    unfold A
    infer_instance
  have ht (p : Equiv.Perm (Fin f)) : IsFiniteMeasure (∑ t, A p t).variation :=
    finiteVariation_sum _ _ (fun t _ => ha p t)
  have := finiteVariation_sum Finset.univ _ (fun p _ => ht p)
  unfold referenceUV_torusRestoredCoefficient referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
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
    (referenceUV_torusRestoredOrderedCoefficient L hL v (χ ∘ t.symm) (α ∘ p.symm) M h n
      ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t) = _
  rw [referenceUV_torusRestoredOrderedCoefficient_eq_restoreCoefficient L hL v hv]

end TiltedIsing.Impl.RG
