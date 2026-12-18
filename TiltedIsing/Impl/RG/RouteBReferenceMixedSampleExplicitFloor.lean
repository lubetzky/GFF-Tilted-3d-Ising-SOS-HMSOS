-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedCutoff
import TiltedIsing.Impl.RG.ReferencePlanarPhysicalPositions
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingTuple
import TiltedIsing.Impl.RG.ReferencePlanarSamplerBound
import Mathlib.Tactic

/-! # Weighted rows of the compact mixed reference seed -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem slotSample_enorm_le {n : ℕ}
    (k : Fin n → ℝ × ℝ → ℂ) (μ : VectorMeasure (Fin n → ℝ × ℝ) ℂ)
    (y : Fin n → ℤ × ℤ) :
    ‖routeB_slotSample k μ y‖ₑ ≤
      ∫⁻ w, ∫⁻ u, ∏ i, ‖k i (w + u i - rgIntegerDisplacement (y i))‖ₑ ∂μ.variation := by
  have hB : ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  unfold routeB_slotSample
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  refine (mul_le_mul' hB le_rfl).trans_eq ?_
  rw [one_mul]
  refine lintegral_congr fun u => ?_
  simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]

private theorem anchored_slot_row_sum
    (n : ℕ) (a : Fin (n + 1) → (ℤ × ℤ) → ℝ≥0∞) (C W : ℝ≥0∞)
    (h : ∀ i : Fin n, ∑' z, a i.succ z ≤ C) :
    ∑' y : RGAnchoredPositionTuple n, W * ∏ i, a i (y.val i) ≤ a 0 0 * (C ^ n * W) := by
  rw [← (referencePlanar_anchoredEquiv n).tsum_eq]
  simp only [o4Ward_anchoredTuple_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ← mul_assoc, ENNReal.tsum_mul_left]
  have hprod := referencePlanar_tsum_pi_prod_le n (fun i => a i.succ) (fun _ => C) h
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact (mul_le_mul' le_rfl hprod).trans_eq (by ac_rfl)

private theorem slotSample_weighted_integral_le {n : ℕ}
    (κ : ℝ) (hκ : 0 ≤ κ) (k : Fin (n + 1) → ℝ × ℝ → ℂ)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) (y : RGAnchoredPositionTuple n) :
    let W := referencePlanar_steinerWeight (I := Fin (n + 1)) κ
    let K (i : Fin (n + 1)) (x : ℝ × ℝ) (z : ℤ × ℤ) :=
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k i (x - rgIntegerDisplacement z)‖ₑ
    let G (p : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ)) :=
      W p.2 * ∏ i, K i (p.1 + p.2 i) (y.val i)
    W (fun i => rgIntegerDisplacement (y.val i)) * ‖routeB_slotSample k μ y.val‖ₑ ≤
      ∫⁻ w, ∫⁻ u, G (w,u) ∂μ.variation := by
  intro W K G
  refine (mul_le_mul' le_rfl (slotSample_enorm_le k μ y.val)).trans ?_
  have hWt : W (fun i => rgIntegerDisplacement (y.val i)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hWt]
  refine lintegral_mono fun w => ?_
  rw [← lintegral_const_mul' _ _ hWt]
  refine lintegral_mono fun u => ?_
  let z (i : Fin (n + 1)) := rgIntegerDisplacement (y.val i)
  change W z * (∏ i, ‖k i (w + u i - z i)‖ₑ) ≤ G (w,u)
  unfold G K
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have hDec : (Classical.decEq (ℝ × ℝ)) = (fun a b => instDecidableEqProd a b) :=
    Subsingleton.elim _ _
  let weight (de : DecidableEq (ℝ × ℝ)) (x : Fin (n + 1) → ℝ × ℝ) :=
    ENNReal.ofReal (@referenceUV_steinerTupleWeight _ _ _ _ de κ x)
  let edge := ∏ i, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (w + u i) (z i))
  have hglue : weight (Classical.decEq _) z ≤ weight (Classical.decEq _) u * edge :=
    referencePlanar_steiner_glue κ hκ w u z
  rw [hDec] at hglue
  exact hglue

private theorem slotSample_weighted_le (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ)
    (k : Fin (n + 1) → ℝ × ℝ → ℂ) (hk : ∀ i, Measurable (k i)) (C : ℝ≥0∞)
    (hrow : ∀ i (x : ℝ × ℝ), (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k i (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    ∑' y : RGAnchoredPositionTuple n,
      referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
        ‖routeB_slotSample k μ y.val‖ₑ ≤
      C ^ (n + 1) * ∫⁻ u, referencePlanar_steinerWeight κ u ∂μ.variation := by
  classical
  let W := referencePlanar_steinerWeight (I := Fin (n + 1)) κ
  let K (i : Fin (n + 1)) (x : ℝ × ℝ) (z : ℤ × ℤ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
      ‖k i (x - rgIntegerDisplacement z)‖ₑ
  let G (y : RGAnchoredPositionTuple n) (p : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ)) :=
    W p.2 * ∏ i, K i (p.1 + p.2 i) (y.val i)
  have hW : Measurable W := referencePlanar_steinerWeight_measurable κ
  have hK (i) (z) : Measurable (fun x => K i x z) := by
    have he : Continuous (fun x => referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    exact (ENNReal.measurable_ofReal.comp he.measurable).mul
      ((hk i).comp (measurable_id.sub_const _)).enorm
  have hG (y) : Measurable (G y) :=
    (hW.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ =>
      (hK i (y.val i)).comp (measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)))
  have hOne (y : RGAnchoredPositionTuple n) :
      W (fun i => rgIntegerDisplacement (y.val i)) * ‖routeB_slotSample k μ y.val‖ₑ ≤
        ∫⁻ w, ∫⁻ u, G y (w,u) ∂μ.variation := by
    exact slotSample_weighted_integral_le κ hκ k μ y
  have hZ0 : rgIntegerDisplacement 0 = 0 := by ext <;> simp [rgIntegerDisplacement]
  have hsum (w) (u : Fin (n + 1) → ℝ × ℝ) (hu : u 0 = 0) :
      (∑' y, G y (w,u)) ≤ K 0 w 0 * (C ^ n * W u) := by
    have hh := anchored_slot_row_sum n (fun i => K i (w + u i)) C (W u)
      (fun i => hrow i.succ (w + u i.succ))
    simpa only [hu, add_zero, G] using hh
  have hroot : (∫⁻ w, K 0 w 0) ≤ C := by
    simp only [K, hZ0, sub_zero]
    exact referencePlanar_rootIntegral_le κ (k 0) (hk 0) C (hrow 0)
  calc _ ≤ ∑' y, ∫⁻ w, ∫⁻ u, G y (w,u) ∂μ.variation := ENNReal.tsum_le_tsum hOne
    _ = ∫⁻ w, ∫⁻ u, ∑' y, G y (w,u) ∂μ.variation :=
      referencePlanar_tsum_iterated_lintegral μ.variation G hG
    _ ≤ ∫⁻ w, ∫⁻ u, K 0 w 0 * (C ^ n * W u) ∂μ.variation :=
      lintegral_mono fun w => lintegral_mono_ae (hpin.mono (hsum w))
    _ = (∫⁻ w, K 0 w 0) * (C ^ n * ∫⁻ u, W u ∂μ.variation) := by
      rw [← lintegral_mul_const _ (hK 0 0)]
      refine lintegral_congr fun w => ?_
      rw [lintegral_const_mul _ (hW.const_mul _), lintegral_const_mul _ hW]
    _ ≤ C ^ (n + 1) * ∫⁻ u, W u ∂μ.variation := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul' hroot le_rfl

namespace Packet3

open TiltedIsing.Impl.Reference

private theorem circularSampling_steinerRows :
    let C := jetCircularSampling_row_bound.choose
    let c := jetCircularSampling_row_bound.choose_spec.choose
    0 < C ∧ 0 < c ∧ ∀ (s d κ : ℝ),
      0 < s → s ≤ d → d ≤ Real.pi / 2 → 0 ≤ κ → κ ≤ c * Real.sqrt s / 4 →
      ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
          ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
            (x - rgIntegerDisplacement z)‖ₑ) ≤
        ENNReal.ofReal ((2 + 48 / (c * Real.sqrt s / 2)^4) * C) := by
  intro C c
  obtain ⟨hC, hc, hrow⟩ := jetCircularSampling_row_bound.choose_spec.choose_spec
  refine ⟨hC, hc, ?_⟩
  intro s d κ hs hsd hπ hκ hκc x
  let β := c * Real.sqrt s / 2
  let A := 2 + 48 / β ^ 4
  have hβ : 0 < β := by dsimp [β]; positivity
  let k := shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
  let R (z : ℤ × ℤ) := Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖))
  have hweight (z : ℤ × ℤ) :
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) ≤
        ENNReal.ofReal A * ENNReal.ofReal (R z) := by
    rw [← ENNReal.ofReal_mul (by dsimp [A]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    let u := Real.sqrt ‖x - rgIntegerDisplacement z‖
    have hu : u ^ 2 = ‖x - rgIntegerDisplacement z‖ := Real.sq_sqrt (norm_nonneg _)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hκβ : 2 * κ ≤ β := by dsimp [β]; linarith
    unfold referenceUV_steinerEdgeWeight
    rw [dist_eq_norm]
    change (1 + ‖x - rgIntegerDisplacement z‖)^2 * Real.exp (2 * κ * u) ≤ A * R z
    rw [← hu]
    calc
      _ ≤ (A * Real.exp (β * u)) * Real.exp (β * u) :=
        mul_le_mul (referenceTorus_sq_one_add_sq_le_exp β hβ u hu0)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκβ hu0))
          (by positivity) (by dsimp [A]; positivity)
      _ = A * R z := by
        rw [mul_assoc, ← Real.exp_add]
        change A * Real.exp (β * u + β * u) = A * Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖))
        rw [Real.sqrt_mul hs.le]
        change A * Real.exp (β * u + β * u) = A * Real.exp (c * (Real.sqrt s * u))
        congr 2
        dsimp [β]
        ring
  change _ ≤ ENNReal.ofReal (A * C)
  calc
    _ ≤ ∑' z : ℤ × ℤ, ENNReal.ofReal A *
        (‖k (x - rgIntegerDisplacement z)‖ₑ * ENNReal.ofReal (R z)) := by
      refine ENNReal.tsum_le_tsum fun z => (mul_le_mul' (hweight z) le_rfl).trans_eq ?_
      ac_rfl
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal C := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (hrow s d hs.le hsd (hs.trans_le hsd) hπ c hc.le le_rfl x)
    _ = _ := (ENNReal.ofReal_mul (by dsimp [A]; positivity)).symm

theorem routeBReferenceMixedSample_weighted_le_of_explicit_floor :
    let c := jetCircularSampling_row_bound.choose_spec.choose
    0 < c ∧ ∀ (s : ℝ), 0 < s →
    ∃ B > 0, ∀ (G : AdaptedInfraredCutoffData) (b : ℝ),
      s ≤ jetEnlargedSamplingRadius G 0 → s ≤ b → 2 * b < Real.pi →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c * Real.sqrt s / 4 →
      ∀ (f m : ℕ) (hf : 2 ≤ f) (M : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ),
      IsFiniteMeasure M.variation →
      (∀ᵐ u ∂M.variation, u (.inl ⟨0, by omega⟩) = 0) →
      let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
        (packet7C3PositionScale_pos G)).symm
      ∑' y : RGAnchoredPositionTuple (f+m-1),
        referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
          ‖routeBReferenceMixedSample G f m hf b M y.val‖ₑ ≤
        ENNReal.ofReal (B^(f+m-1+1)) * ∫⁻ u,
          referencePlanar_steinerWeight κ (e ∘ u) ∂M.variation := by
  intro c
  let C := jetCircularSampling_row_bound.choose
  obtain ⟨hC, hc, hrow⟩ := circularSampling_steinerRows
  refine ⟨hc, ?_⟩
  intro s hs
  let B := (2 + 48 / (c * Real.sqrt s / 2)^4) * C
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro G b hField hSource hbπ κ hκ hκc f m hf M hM hpin e
  obtain ⟨_, hFπ⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0
  let E := nativeUVC3LatticeSlots f m hf
  let U := M.map (fun u => u ∘ E)
  let ν := U.map (fun u => e ∘ u)
  let d := routeBReferenceSlotRadius G f m hf b
  let k (i) := shellInverseFourierInterpolation (jetCircularSamplingCutoff (d i))
  have hd (i) : s ≤ d i ∧ d i ≤ Real.pi / 2 := by
    cases h : E i
    · exact ⟨by simp only [d, routeBReferenceSlotRadius, ← show E = nativeUVC3LatticeSlots f m hf from rfl, h,
          Sum.elim_inl]; exact hField, by
        simp only [d, routeBReferenceSlotRadius, ← show E = nativeUVC3LatticeSlots f m hf from rfl, h, Sum.elim_inl]
        linarith⟩
    · exact ⟨by simp only [d, routeBReferenceSlotRadius, ← show E = nativeUVC3LatticeSlots f m hf from rfl, h,
          Sum.elim_inr]; exact hSource, by
        simp only [d, routeBReferenceSlotRadius, ← show E = nativeUVC3LatticeSlots f m hf from rfl, h, Sum.elim_inr]
        linarith⟩
  have : IsFiniteMeasure M.variation := hM
  have : IsFiniteMeasure U.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hE : Measurable (fun u : (Fin f ⊕ Fin m) → ℝ × ℝ => u ∘ E) :=
    Measurable.of_eval fun i => measurable_pi_apply (E i)
  have he : Measurable (fun u : Fin (f+m-1+1) → ℝ × ℝ => e ∘ u) :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  have hU : ∀ᵐ u ∂U.variation, u 0 = 0 := by
    refine ae_mono VectorMeasure.variation_map_le
      ((ae_map_iff hE.aemeasurable ((measurable_pi_apply 0) (measurableSet_singleton 0))).mpr ?_)
    simpa only [Function.comp_apply, E, nativeUVC3LatticeSlots_zero, Set.mem_singleton_iff]
      using hpin
  have hν := referencePlanar_positionMap_pin e 0 U hU
  have hmass := slotSample_weighted_le κ hκ (f+m-1) k
    (fun i => (jetF54Sampling_continuous (d i) (hs.trans_le (hd i).1)).measurable)
    (ENNReal.ofReal B) (fun i => hrow s (d i) κ hs (hd i).1 (hd i).2 hκ hκc) ν hν
  have hvariation :
      (∫⁻ u, referencePlanar_steinerWeight κ u ∂ν.variation) ≤
        ∫⁻ u, referencePlanar_steinerWeight κ (e ∘ u) ∂M.variation := by
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) he]
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
    change (∫⁻ u, ((referencePlanar_steinerWeight κ) ∘ (fun u => e ∘ u)) u
        ∂Measure.map (fun u => u ∘ E) M.variation) = _
    rw [lintegral_map ((referencePlanar_steinerWeight_measurable κ).comp he) hE]
    refine lintegral_congr fun u => ?_
    have hImage : (Finset.univ.image (fun i => e (u (E i)))) =
        Finset.univ.image (fun i => e (u i)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨E i, hi⟩,
        fun ⟨i, hi⟩ => ⟨E.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩⟩
    change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image fun i => e (u (E i)))) =
      ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image fun i => e (u i)))
    rw [hImage]

  change _ ≤ ENNReal.ofReal (B^(f+m-1+1)) * _
  rw [ENNReal.ofReal_pow (by dsimp [B]; positivity)]
  exact hmass.trans (mul_le_mul' le_rfl hvariation)

end TiltedIsing.Impl.RG.Packet3
