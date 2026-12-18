-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVWeightedEndpointSampling
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import Mathlib.Tactic

/-! # Weighted reconstruction on pinned torus charts -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The full weight of the sampled positions pays for each
reconstruction segment separately. This includes the squared
diameter and applies when several positions coincide. -/
theorem referenceUV_steinerTupleWeight_reconstruction_le
    {I G : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace G]
    (κ : ℝ) (hκ : 0 ≤ κ) (x y : I → G) :
    letI : DecidableEq G := Classical.decEq G
    referenceUV_steinerTupleWeight κ y ≤ referenceUV_steinerTupleWeight κ x *
      ∏ i, referenceUV_steinerEdgeWeight κ (x i) (y i) := by
  classical
  let X := Finset.univ.image x
  let Y := Finset.univ.image y
  have hY : (X ∪ Y).Nonempty :=
    ⟨x (Classical.choice inferInstance), Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have H (F : Finset I) :
      referenceUV_steinerWeight κ (X ∪ F.image y) ≤
        referenceUV_steinerWeight κ X*∏ j ∈ F, referenceUV_steinerEdgeWeight κ (x j) (y j) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      have he : X ∪ (insert i F).image y = (X ∪ F.image y) ∪ {y i} := by
        ext z
        simp only [Finset.image_insert, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have H := referenceUV_steinerWeight_union_le κ hκ (X ∪ F.image y) {y i}
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (Finset.mem_singleton_self (y i))
      rw [show referenceUV_steinerWeight κ {y i} = 1 by
        simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton], mul_one] at H
      rw [he, Finset.prod_insert hi]
      refine H.trans ((mul_le_mul_of_nonneg_right ih ?_).trans_eq ?_)
      · unfold referenceUV_steinerEdgeWeight
        positivity
      · ring
  exact (referenceUV_steinerWeight_mono κ hκ hY Finset.subset_union_right).trans (H Finset.univ)

private theorem restorePinned_weight
    (n : ℕ) (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (t : ReferenceUVSquareTorus L) (z : Fin (n+1) → ℝ × ℝ) :
    letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ
      (Fin.cons t (fun i => referenceUV_toSquareTorus L (z i.succ)+t))) =
        referenceUV_torusSteinerWeight L κ (Fin.cons 0 (z ∘ Fin.succ)) := by
  classical
  let u : Fin (n+1) → ℝ × ℝ := Fin.cons 0 (z ∘ Fin.succ)
  let Q := referenceUV_toSquareTorus L
  have he : Fin.cons t (fun j : Fin n => Q (z j.succ)+t) =
      fun i => Q (referenceUV_restoreLift L (t,u) i) := by
    funext i
    have hh : Q (referenceUV_restoreLift L (t,u) i) = Q (u i)+t :=
      referenceUV_squareCellLift_quotient L _
    rw [hh]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [u, Fin.cons_zero, show Q 0 = 0 from rfl, zero_add]
    · simp only [u, Fin.cons_succ, Function.comp_apply]
  letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _
  have hw := congrArg (fun x => ENNReal.ofReal (referenceUV_steinerTupleWeight κ x)) he
  refine hw.trans ?_
  have H := referenceUV_torusSteinerWeight_restore L κ (t,u)
  unfold referenceUV_torusSteinerWeight at H ⊢
  let d₀ : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _
  let d₁ : DecidableEq (ReferenceUVSquareTorus L) := fun a b => instDecidableEqProd a b
  let K (d : DecidableEq (ReferenceUVSquareTorus L)) :=
    ENNReal.ofReal (@referenceUV_steinerTupleWeight (Fin (n+1)) (ReferenceUVSquareTorus L)
      _ _ d κ (fun i => Q (referenceUV_restoreLift L (t,u) i)))
  exact (congrArg K (Subsingleton.elim d₀ d₁)).trans H

/-- Weighted reconstruction of a pinned torus row. The root is
integrated once and all other positions pay the translated row
bounds. The image signs may be included in the integrand. -/
theorem referenceUV_torusRootedReconstruction_weighted_le
    {P : Type*} [Fintype P] (n : ℕ) (L : ℝ) [Fact (0 < L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (p₀ : ReferenceUVSquareTorus L) (p : P → ReferenceUVSquareTorus L)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ z ∂μ.variation, z 0 = 0)
    (k₀ : ReferenceUVSquareTorus L → ℂ) (k : Fin n → ReferenceUVSquareTorus L → ℂ)
    (hk₀ : Measurable k₀) (hk : ∀ i, Measurable (k i))
    (s : (Fin n → P) → ReferenceUVSquareTorus L × (Fin (n+1) → ℝ × ℝ) → ℂ)
    (hs : ∀ a z, ‖s a z‖ₑ ≤ 1)
    (C : Fin n → ℝ≥0∞) :
    let Q := referenceUV_toSquareTorus L
    let D := ReferenceUVSquareTorus L
    let w (u : Fin (n+1) → D) :=
      ENNReal.ofReal (letI : DecidableEq D := Classical.decEq _
        referenceUV_steinerTupleWeight κ u)
    let e (a b : D) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ a b)
    let φ₀ (t : D) := e t p₀*‖k₀ (t-p₀)‖ₑ
    let φ (i : Fin n) (t u : D) := e t u*‖k i (t-u)‖ₑ
    (∀ i t, ∑ a : P, φ i t (p a) ≤ C i) →
    let K (a : Fin n → P) (z : D × (Fin (n+1) → ℝ × ℝ)) :=
      s a z*k₀ (z.1-p₀)*∏ i : Fin n, k i (Q (z.2 i.succ)+z.1-p (a i))
    let σ := (volume.withDensityᵥ fun _ : D => (1 : ℂ)).prod μ (ContinuousLinearMap.mul ℝ ℂ)
    (∑ a : Fin n → P, w (Fin.cons p₀ (p ∘ a)) *
      ‖∫ᵛ z, K a z ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ) ≤
      (∏ i, C i) *
        ((∫⁻ t, φ₀ t ∂volume) * ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation) := by
  classical
  intro Q D w e φ₀ φ hrow K σ
  let W (a : Fin n → P) := w (Fin.cons p₀ (p ∘ a))
  let w' (u : Fin (n+1) → ℝ × ℝ) := referenceUV_torusSteinerWeight L κ (Fin.cons 0 (u ∘ Fin.succ))
  let b (i : Fin n) (z : D × (Fin (n+1) → ℝ × ℝ)) (a : P) :=
    φ i (Q (z.2 i.succ)+z.1) (p a)
  have hw' : Measurable w' := (referenceUV_torusSteinerWeight_measurable L κ).comp
    (Measurable.of_eval fun i => Fin.cases (by simpa only [Fin.cons_zero] using measurable_const)
      (fun j => by simpa only [Fin.cons_succ, Function.comp_apply] using (measurable_pi_apply j.succ)) i)
  have hed (u : D) : Measurable (fun t => e t u) := by
    unfold e referenceUV_steinerEdgeWeight
    fun_prop
  have hφ₀ : Measurable φ₀ :=
    (hed p₀).mul ((hk₀.comp (measurable_id.sub measurable_const)).enorm)
  have hb (i : Fin n) (a : P) : Measurable (fun z => b i z a) := by
    have h : Measurable (fun t => φ i t (p a)) :=
      (hed (p a)).mul (((hk i).comp (measurable_id.sub measurable_const)).enorm)
    exact h.comp (((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply i.succ).comp measurable_snd)).add measurable_fst)
  have hglue (a : Fin n → P) (z : D × (Fin (n+1) → ℝ × ℝ)) :
      W a * ‖K a z‖ₑ ≤ (φ₀ z.1*w' z.2)*∏ i, b i z (a i) := by
    let x : Fin (n+1) → D := Fin.cons z.1 (fun i => Q (z.2 i.succ)+z.1)
    let y : Fin (n+1) → D := Fin.cons p₀ (p ∘ a)
    have h := ENNReal.ofReal_le_ofReal (referenceUV_steinerTupleWeight_reconstruction_le κ hκ x y)
    rw [ENNReal.ofReal_mul (by unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold referenceUV_steinerEdgeWeight; positivity)] at h
    have hxy : w y ≤ w' z.2*∏ i, e (x i) (y i) := by
      have hw : w x = w' z.2 := restorePinned_weight n L κ z.1 z.2
      exact h.trans_eq (congrArg (fun v => v * ∏ i, e (x i) (y i)) hw)
    have hK : ‖K a z‖ₑ ≤ ‖k₀ (z.1-p₀)‖ₑ*∏ i : Fin n, ‖k i (Q (z.2 i.succ)+z.1-p (a i))‖ₑ := by
      unfold K
      rw [enorm_mul, enorm_mul]
      apply mul_le_mul' (mul_le_of_le_one_left' (hs a z))
      simpa only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)] using
        le_rfl (a := ∏ i : Fin n, ENNReal.ofReal ‖k i (Q (z.2 i.succ)+z.1-p (a i))‖)

    refine (mul_le_mul' hxy hK).trans_eq ?_
    simp only [Fin.prod_univ_succ, x, y, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, φ, φ₀, b,
      Finset.prod_mul_distrib]
    ring
  have H := referenceUV_rootedEndpoint_sampling_bound_of_gluing n (volume : Measure D) μ
    K w' W φ₀ b C hw' hφ₀ hb hglue (fun i z => hrow i (Q (z.2 i.succ)+z.1))
  have he : (∫⁻ z, w' z ∂μ.variation) = ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation := by
    apply lintegral_congr_ae
    filter_upwards [hpin] with z hz
    have hz' : Fin.cons 0 (z ∘ Fin.succ) = z := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simpa only [Fin.cons_zero] using hz.symm
    unfold w'
    rw [hz']
  rwa [he] at H

end TiltedIsing.Impl.RG
