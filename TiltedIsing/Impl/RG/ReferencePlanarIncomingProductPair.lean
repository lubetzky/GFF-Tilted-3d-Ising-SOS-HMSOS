-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
public import TiltedIsing.Impl.RG.ReferencePlanarIncomingHistoryWrap
import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionSupport
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.RG.ReferencePlanarTorusLift
import Mathlib.Tactic

/-! # Signed periodization under the incoming coefficient product -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem coefficientProduct_pair_succ_of_bounded {n : ℕ}
    {X : Fin (n+1) → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (F : (∀ i, X i) → ℂ) (hF : Measurable F) (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B) :
    let e := (MeasurableEquiv.piFinSuccAbove X 0).symm
    let ρ := referenceUV_coefficientProduct (fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i))
    let mul := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, F x ∂[mul; referenceUV_coefficientProduct μ]) =
      ∫ᵛ x, (∫ᵛ y, F (e (x,y)) ∂[mul; ρ]) ∂[mul; μ 0] := by
  intro e ρ mul
  have : IsFiniteMeasure ρ.variation := referenceUV_coefficientProduct_finite _
  change (∫ᵛ x, F x ∂[mul; ((μ 0).prod ρ mul).map e]) = _
  rw [VectorMeasure.integral_map_equiv e F]
  have hi : Integrable (fun p => F (e p)) ((μ 0).variation.prod ρ.variation) :=
    Integrable.of_bound (hF.comp e.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => hb (e p))
  exact VectorMeasure.integral_prod (A := mul) (B := mul) (C := mul) (D := mul) hi
    (by intro x y z; simp only [mul, ContinuousLinearMap.mul_apply']; ring)

open scoped Classical in
private theorem wrapSign_mul_eq_piecewise {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    ((referenceUV_positiveWrap L j).piecewise
      (F ∘ referenceUV_wrapReanchor L j) (-(F ∘ referenceUV_wrapReanchor L j))) x =
      referenceUV_liftSign (referenceUV_wrapImages L j x) * F (referenceUV_wrapReanchor L j x) := by
  classical
  let s := referenceUV_liftSign (referenceUV_wrapImages L j x)
  have hs : s ^ 2 = 1 := by
    unfold s referenceUV_liftSign
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun _ _ => referenceUV_imageSign_sq _
  rcases sq_eq_one_iff.mp hs with hs' | hs'
  · have hx : x ∈ referenceUV_positiveWrap L j := hs'
    rw [Set.piecewise_eq_of_mem _ _ _ hx]
    change F (referenceUV_wrapReanchor L j x) = s * _
    rw [hs', one_mul]
  · have hx : x ∉ referenceUV_positiveWrap L j := by
      intro hx
      change s = 1 at hx
      have h : (1 : ℂ) = -1 := hx.symm.trans hs'
      norm_num at h
    rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    change -F (referenceUV_wrapReanchor L j x) = s * _
    rw [hs', neg_one_mul]

/-- A bounded joint test of independently periodized blocks pairs
with the original incoming coefficient product against the pulled-back
test and the product of the actual incoming image signs. -/
theorem referencePlanar_wrappedCoefficientProduct_complexPair
    {n : ℕ} (L : ℝ) [Fact (0 < L)] {f q : Fin n → ℕ}
    (j : ∀ i, Fin (f i) ⊕ Fin (q i))
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hb : ∀ x, ‖F x‖ ≤ B) :
    let M := ContinuousLinearMap.mul ℝ ℂ
    let p := fun i => referenceUV_wrapReanchor L (j i)
    let s := fun i x => referenceUV_liftSign (referenceUV_wrapImages L (j i) x)
    (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_wrappedCoefficientReanchor L (j i) (μ i))]) =
      ∫ᵛ x, ((∏ i, s i (x i)) * F (fun i => p i (x i))) ∂[M; referenceUV_coefficientProduct μ] := by
  classical
  induction n with
  | zero =>
    intro M p s
    have he (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) : (fun i => p i (x i)) = x := by
      funext i
      exact Fin.elim0 i
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, he, referenceUV_coefficientProduct]
  | succ n ih =>
    intro M p s
    let X (i : Fin (n+1)) := (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ
    let l : Fin n → Fin (n+1) := (0 : Fin (n+1)).succAbove
    let e := (MeasurableEquiv.piFinSuccAbove X 0).symm
    let W i := referenceUV_wrappedCoefficientReanchor L (j i) (μ i)
    have (i : Fin (n+1)) : IsFiniteMeasure (W i).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j i) (μ i))
    let ν := referenceUV_coefficientProduct (fun i : Fin n => W (l i))
    let ρ := referenceUV_coefficientProduct (fun i : Fin n => μ (l i))
    have : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite _
    have : IsFiniteMeasure ρ.variation := referenceUV_coefficientProduct_finite _
    have hp (i : Fin (n+1)) : Measurable (p i) := referenceUV_wrapReanchor_measurable L (j i)
    have hs (i : Fin (n+1)) : Measurable (s i) :=
      (measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable L (j i))
    have hsn (i : Fin (n+1)) (x : X i) : ‖s i x‖ = 1 := by
      apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) zero_le_one).mp
      rw [ofReal_norm, ENNReal.ofReal_one]
      exact referenceUV_liftSign_enorm _
    let A (x : ∀ i, X i) := (∏ i, s i (x i)) * F (fun i => p i (x i))
    have hA : Measurable A :=
      (Finset.measurable_prod _ fun i _ => (hs i).comp (measurable_pi_apply i)).mul
        (hF.comp (Measurable.of_eval fun i => (hp i).comp (measurable_pi_apply i)))
    have hAb (x : ∀ i, X i) : ‖A x‖ ≤ B := by
      simp only [A, norm_mul, norm_prod, hsn, Finset.prod_const_one, one_mul]
      exact hb _
    change (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct W]) =
      ∫ᵛ x, A x ∂[M; referenceUV_coefficientProduct μ]
    rw [coefficientProduct_pair_succ_of_bounded W F hF B hb,
      coefficientProduct_pair_succ_of_bounded μ A hA B hAb]
    let T (x : X 0) := ∫ᵛ y, F (e (x,y)) ∂[M; ν]
    have hT : Measurable T :=
      (hF.comp e.measurable).stronglyMeasurable.integral_vectorMeasure_prod_right'.measurable
    have hbT (x : X 0) : ‖T x‖ ≤ B * ‖M‖ * ν.variation.real Set.univ :=
      VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => hb (e (x,y)))
    change (∫ᵛ x, T x ∂[M; W 0]) = ∫ᵛ x, (∫ᵛ y, A (e (x,y)) ∂[M; ρ]) ∂[M; μ 0]
    change (∫ᵛ x, T x ∂[M; referenceUV_wrappedCoefficientReanchor L (j 0) (μ 0)]) = _
    rw [referenceUV_wrappedCoefficientReanchor_complexPair L (j 0) (μ 0) T hT _ hbT]
    apply VectorMeasure.integral_congr_ae
    filter_upwards with x
    rw [wrapSign_mul_eq_piecewise]
    change s 0 x * T (p 0 x) = _
    let a (y : ∀ i : Fin n, X (l i)) := (∏ i : Fin n, s (l i) (y i)) *
      F (e (p 0 x, fun i => p (l i) (y i)))
    have ha : Measurable a := by
      apply Measurable.mul
      · exact Finset.measurable_prod _ fun i _ => (hs (l i)).comp (measurable_pi_apply i)
      · exact (hF.comp e.measurable).comp
          (measurable_const.prodMk (Measurable.of_eval fun i => (hp (l i)).comp (measurable_pi_apply i)))
    have hab (y : ∀ i : Fin n, X (l i)) : ‖a y‖ ≤ B := by
      simp only [a, norm_mul, norm_prod, hsn, Finset.prod_const_one, one_mul]
      exact hb _
    have htail : T (p 0 x) = ∫ᵛ y, a y ∂[M; ρ] :=
      ih (fun i => j (l i)) (fun i => μ (l i)) (fun y => F (e (p 0 x, y)))
        ((hF.comp e.measurable).comp (measurable_const.prodMk measurable_id))
        (fun y => hb (e (p 0 x, y)))
    have hsplit (y : ∀ i : Fin n, X (l i)) :
        A (e (x,y)) = s 0 x * a y := by
      have hxy := e.symm_apply_apply (x,y)
      have h0 : e (x,y) 0 = x := congrArg Prod.fst hxy
      have hl (i : Fin n) : e (x,y) (l i) = y i := congrFun (congrArg Prod.snd hxy) i
      have hep : (fun i => p i (e (x,y) i)) = e (p 0 x, fun i => p (l i) (y i)) := by
        apply e.symm.injective
        rw [e.symm_apply_apply]
        apply Prod.ext
        · change p 0 (e (x,y) 0) = p 0 x
          rw [h0]
        · funext i
          change p (l i) (e (x,y) (l i)) = p (l i) (y i)
          rw [hl]
      have hprod : (∏ i, s i (e (x,y) i)) = s 0 x * ∏ i : Fin n, s (l i) (y i) := by
        rw [Fin.prod_univ_succAbove _ 0, h0]
        change s 0 x * (∏ i : Fin n, s (l i) (e (x,y) (l i))) = _
        simp_rw [hl]
      dsimp only [A, a]
      rw [hprod, hep, mul_assoc]
    rw [htail]
    simp_rw [hsplit]
    symm
    exact referenceUV_pair_const_mul ρ a
      (Integrable.of_bound ha.aestronglyMeasurable B (Filter.Eventually.of_forall hab)) (s 0 x)

open Grassmann in
/-- A tested torus BBF history pairs identically with the original
pinned incoming coefficient measures and with their signed
periodizations. This identity moves the input periodizations before
using the one-history finite-size comparison. -/
theorem referencePlanar_torusHistory_pair_wrap_incoming_of_bounded
    {b₀ : ℕ} [Nonempty (Fin b₀)] {Y : Type*} [MeasurableSpace Y]
    {q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin b₀) (q+q+n)) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin b₀))) (_hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (_hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool)
    (f g : Fin b₀ → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (src : Fin q' → Σ i, Fin (g i))
    (i₀ : ∀ i, Fin (f i) ⊕ Fin (g i))
    (j : Fin n ⊕ Fin q') (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ)
    (_hF : Measurable F) (B : ℝ) (_hB : ∀ x, ‖F x‖ ≤ B)
    (ν : Measure Y) [IsFiniteMeasure ν] (Z : Y → Fin b₀ → ℝ × ℝ) (_hZ : Measurable Z)
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (_hp : ∀ i, ∀ᵐ x ∂(μ i).variation, x (i₀ i) = 0) :
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let field (u : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (k : Fin (q+q+n)) :=
      u (pick k).1 (.inl (pick k).2)
    let out (u : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      Sum.elim (fun i : Fin n => field u (Fin.natAdd (q+q) i))
        (fun i => u (src i).1 (.inr (src i).2))
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
    let eval (u' : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) (t : Y) :=
      let o := fun i => out u' i + Z t (owner i)
      let T := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => field u' (b i) + Z t (a.blackVertex i))
        (fun i => field u' (w i) + Z t (a.whiteVertex i))
      (referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)) *
        referenceUV_markedDensity a id id e T u S H
    let read v := ∫ t, eval v t ∂ν
    let M₀ := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ v, read v ∂[M₀; referenceUV_coefficientProduct
      (fun i => referenceUV_wrappedCoefficientReanchor L (i₀ i) (μ i))]) =
      ∫ᵛ v, read v ∂[M₀; referenceUV_coefficientProduct μ] := by
  classical
  intro b w field out owner eval read M₀
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let P (x : X × Y) (i : Fin q) := field x.1 (b i) + Z x.2 (a.blackVertex i)
  let Q (x : X × Y) (i : Fin q) := field x.1 (w i) + Z x.2 (a.whiteVertex i)
  let T (x : X × Y) := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ (P x) (Q x)
  let o (x : X × Y) (i : Fin n ⊕ Fin q') := out x.1 i + Z x.2 (owner i)
  let D (C : Fin q → Fin q → ℂ) := referenceUV_markedDensity a id id e (Matrix.of C) u S H
  let E (x : X × Y) := eval x.1 x.2
  have hd : Continuous D :=
    referenceUV_markedDensity_continuous a e u (fun C => Matrix.of C)
      (fun i l => (continuous_apply l).comp (continuous_apply i)) S _hS H
  have hf (k : Fin (q+q+n)) : Measurable (fun x : X => field x k) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hp (i : Fin q) : Measurable (fun x : X × Y => P x i) :=
    ((hf (b i)).comp measurable_fst).add
      ((measurable_pi_apply _).comp (_hZ.comp measurable_snd))
  have hq (i : Fin q) : Measurable (fun x : X × Y => Q x i) :=
    ((hf (w i)).comp measurable_fst).add
      ((measurable_pi_apply _).comp (_hZ.comp measurable_snd))
  have ht : Measurable (fun x : X × Y => fun i l => T x i l) := Measurable.of_eval fun i =>
    Measurable.of_eval fun l => by
      simp only [T, referenceUV_torusOccurrenceCovariance_eq_band, referenceUV_bandOccurrenceCovariance,
        Matrix.of_apply]
      by_cases hc : χ i = ψ l
      · simp only [ite_eq_left hc]
        exact ((referencePlanar_torusSpatialBand_continuous L hL M h N (χ i)).neg.measurable).comp
          ((hp i).sub (hq l))
      · simp only [ite_eq_right hc]
        exact measurable_const
  have ho : Measurable o := Measurable.of_eval fun i => by
    have hv : Measurable (fun x : X => out x i) := by
      cases i with
      | inl i => exact hf (Fin.natAdd (q+q) i)
      | inr i => exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    exact (hv.comp measurable_fst).add
      ((measurable_pi_apply _).comp (_hZ.comp measurable_snd))
  have he : Measurable E := by
    exact (((measurable_of_countable referenceUV_liftSign).comp
      ((referenceUV_wrapImages_measurable L j).comp ho)).mul
        (_hF.comp ((referenceUV_wrapReanchor_measurable L j).comp ho))).mul (hd.measurable.comp ht)
  have hm : Measurable read := he.stronglyMeasurable.integral_prod_right'.measurable
  let A (k : ℤ) := ((L ^ 2)⁻¹) *
    (↑(referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (k + 1))).ncard : ℝ) * (2 : ℝ) ^ (-(k - 1))
  let R := ∑ k ∈ Finset.range N, A (h+1+k)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => by dsimp [A]; positivity
  have hband (ω : Bool) (x : ℝ × ℝ) : ‖referenceUV_spatialBand L hL M h N ω x‖ ≤ R := by
    unfold referenceUV_spatialBand R
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      referenceDensityFiniteTorusShellKernel_norm_le_crude L _hL₁ hL M (h+1+k) ω x)
  have hnorm (x : X × Y) : ‖(fun i l => T x i l : Fin q → Fin q → ℂ)‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro l
    simp only [T, referenceUV_torusOccurrenceCovariance_eq_band, referenceUV_bandOccurrenceCovariance,
      Matrix.of_apply]
    split_ifs
    · rw [norm_neg]
      exact hband _ _
    · simpa using hR
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin q → Fin q → ℂ) R).bddAbove_image hd.norm.continuousOn
  have hb (x : X) : ‖read x‖ ≤ (B*C) * ν.real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    have hn₀ : ‖referenceUV_liftSign (referenceUV_wrapImages L j (o (x,z)))‖ = 1 := by
      apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) zero_le_one).mp
      rw [ofReal_norm, ENNReal.ofReal_one]
      exact referenceUV_liftSign_enorm _
    have hd₀ : ‖D (fun i l => T (x,z) i l)‖ ≤ C :=
      hC ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm (x,z), rfl⟩
    change ‖(referenceUV_liftSign (referenceUV_wrapImages L j (o (x,z))) *
      F (referenceUV_wrapReanchor L j (o (x,z)))) * D (fun i l => T (x,z) i l)‖ ≤ B*C
    rw [norm_mul, norm_mul, hn₀, one_mul]
    exact mul_le_mul (_hB _) hd₀ (norm_nonneg _) ((norm_nonneg (F (fun _ => 0))).trans (_hB _))
  rw [referencePlanar_wrappedCoefficientProduct_complexPair L i₀ μ read hm _ hb]
  apply VectorMeasure.integral_congr_ae
  have hp := referenceUV_coefficientProduct_ae_forall μ (fun i x => x (i₀ i) = 0)
    (fun i => measurableSet_eq_fun (measurable_pi_apply (i₀ i)) measurable_const) _hp
  filter_upwards [hp] with v hv
  let c := ∏ i, referenceUV_liftSign (referenceUV_wrapImages L (i₀ i) (v i))
  have ht : read (fun i => referenceUV_wrapReanchor L (i₀ i) (v i)) = c * read v :=
    referencePlanar_torusHistory_integral_wrap_incoming_of_pinned a hn e u S H L hL M h N
      χ ψ f g pick src i₀ v hv j F ν Z
  change c * read (fun i => referenceUV_wrapReanchor L (i₀ i) (v i)) = read v
  have hc : c ^ 2 = 1 := by
    unfold c referenceUV_liftSign
    simp_rw [← Finset.prod_pow, referenceUV_imageSign_sq, Finset.prod_const_one]
  rw [ht, ← mul_assoc, ← pow_two, hc, one_mul]

end TiltedIsing.Impl.RG
