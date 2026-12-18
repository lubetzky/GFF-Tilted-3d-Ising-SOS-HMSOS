-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceProductRestorationChart
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # The centered source product with two independent Haar translations -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Join two lifted coefficients at their marked source slots, before
pinning the surviving output. The potential uses the difference of
the two marked positions in the torus. -/
@[expose] noncomputable def referenceUV_restoredSourceProduct
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  let B := ContinuousLinearMap.mul ℝ ℂ
  let D (p : ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ×
      ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ)) := v (referenceUV_toSquareTorus L
    (p.1 (.inr (Fin.last q₁)) - p.2 (.inr (Fin.last q₂))))
  ((μ.prod ν B).withDensity D B).map (fun p => referenceUV_mergeSourceProduct p.1 p.2)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the two marked sources and concatenating the surviving
slots is a measurable map on the full product space. -/
theorem referenceUV_mergeSourceProduct_measurable
    {f₁ f₂ q₁ q₂ : ℕ} :
    Measurable (fun p : (((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ×
      ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ)) => referenceUV_mergeSourceProduct p.1 p.2) := by
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let Z := (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ
  let keep (p : X × Y) : Z := referenceUV_mergeSourceProduct p.1 p.2
  change Measurable keep
  apply Measurable.of_eval
  rintro (i | i)
  · refine Fin.addCases (motive := fun i => Measurable fun p => keep p (.inl i)) ?_ ?_ i
    · intro k
      simpa [keep, referenceUV_mergeSourceProduct, Function.comp_def, X, Y] using (measurable_pi_apply (Sum.inl k : Fin f₁ ⊕ Fin (q₁+1))).comp
        (measurable_fst : Measurable (Prod.fst : X × Y → X))
    · intro k
      simpa [keep, referenceUV_mergeSourceProduct, Function.comp_def, X, Y] using (measurable_pi_apply (Sum.inl k : Fin f₂ ⊕ Fin (q₂+1))).comp
        (measurable_snd : Measurable (Prod.snd : X × Y → Y))
  · refine Fin.addCases (motive := fun i => Measurable fun p => keep p (.inr i)) ?_ ?_ i
    · intro k
      simpa [keep, referenceUV_mergeSourceProduct, Function.comp_def, X, Y] using
        (measurable_pi_apply (Sum.inr (Fin.castAdd 1 k) : Fin f₁ ⊕ Fin (q₁+1))).comp
          (measurable_fst : Measurable (Prod.fst : X × Y → X))
    · intro k
      simpa [keep, referenceUV_mergeSourceProduct, Function.comp_def, X, Y] using
        (measurable_pi_apply (Sum.inr (Fin.castAdd 1 k) : Fin f₂ ⊕ Fin (q₂+1))).comp
          (measurable_snd : Measurable (Prod.snd : X × Y → Y))

open scoped Classical in
private theorem signedWrapTest_eq
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (z : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    (referenceUV_positiveWrap L j).piecewise (g ∘ referenceUV_wrapReanchor L j)
      (-(g ∘ referenceUV_wrapReanchor L j)) z =
      g (referenceUV_wrapReanchor L j z) * referenceUV_liftSign (referenceUV_wrapImages L j z) := by
  classical
  rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages L j z) with h | h
  · have hz : z ∈ referenceUV_positiveWrap L j := h
    simp [Set.piecewise_eq_of_mem _ _ _ hz, h]
  · have hz : z ∉ referenceUV_positiveWrap L j := by
      change referenceUV_liftSign (referenceUV_wrapImages L j z) ≠ 1
      rw [h]
      norm_num
    simp [Set.piecewise_eq_of_notMem _ _ _ hz, h]

private theorem sourceProduct_translation_integral
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (x : (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) (y : (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ)
    (hx : x (.inr (Fin.last q₁)) = 0) (hy : y (.inr (Fin.last q₂)) = 0)
    (he₁ : Even f₁) (he₂ : Even f₂)
    (g gp : ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) → ℂ)
    (hgp : Measurable gp)
    (signed : ∀ z, gp z = g (referenceUV_wrapReanchor L j z) *
      referenceUV_liftSign (referenceUV_wrapImages L j z)) :
    let T := ReferenceUVSquareTorus L
    let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
    let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let C := fun d => v (referenceUV_toSquareTorus L (-d))
    let D (p : X × Y) := v (referenceUV_toSquareTorus L
      (p.1 (.inr (Fin.last q₁)) - p.2 (.inr (Fin.last q₂))))
    let keep (p : X × Y) := referenceUV_mergeSourceProduct p.1 p.2
    (∫ a : T, ∫ b : T,
      (gp (keep (referenceUV_restoreLift L (a,x), referenceUV_restoreLift L (b,y))) *
        D (referenceUV_restoreLift L (a,x), referenceUV_restoreLift L (b,y))) *
        (referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x)) *
          referenceUV_liftSign (referenceUV_restoreLiftImages L (b,y)))) =
      ((L^2 : ℝ) : ℂ) * ∫ d, gp (referenceUV_restoreSourceProduct j (x,y,d)) * C d ∂m := by
  intro T X Y m C D keep
  let H (x : X) (y : Y) (d : ℝ × ℝ) := gp (referenceUV_restoreSourceProduct j (x,y,d)) * C d
  have hCm : Measurable C := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp measurable_neg)
  let F (d : T) := H x y (referenceUV_squareCellLift L d)
  have hDrestore (a b : T) :
      D (referenceUV_restoreLift L (a,x), referenceUV_restoreLift L (b,y)) =
        C (referenceUV_squareCellLift L (b-a)) := by
    have hsub (v w : ℝ × ℝ) : referenceUV_toSquareTorus L (v-w) =
        referenceUV_toSquareTorus L v - referenceUV_toSquareTorus L w :=
      Prod.ext (AddCircle.coe_sub L v.1 w.1) (AddCircle.coe_sub L v.2 w.2)
    unfold D C
    apply congrArg v
    rw [hsub, show -referenceUV_squareCellLift L (b-a) = 0-referenceUV_squareCellLift L (b-a) by simp,
      hsub, referenceUV_squareCellLift_quotient]
    change referenceUV_toSquareTorus L (referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x _) + a)) -
      referenceUV_toSquareTorus L (referenceUV_squareCellLift L (referenceUV_toSquareTorus L (y _) + b)) =
        referenceUV_toSquareTorus L 0 - (b-a)
    simp only [referenceUV_squareCellLift_quotient, hx, hy]
    have hzero : referenceUV_toSquareTorus L 0 = 0 := by rfl
    rw [hzero, zero_add, zero_add]
    abel
  have hcollapse (a b : T) :
      (gp (keep (referenceUV_restoreLift L (a,x), referenceUV_restoreLift L (b,y))) *
        D (referenceUV_restoreLift L (a,x), referenceUV_restoreLift L (b,y))) *
        (referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x)) *
          referenceUV_liftSign (referenceUV_restoreLiftImages L (b,y))) = F (b-a) := by
    let R₁ := referenceUV_restoreLift L (a,x)
    let R₂ := referenceUV_restoreLift L (b,y)
    let X₀ := referenceUV_mergeSourceProduct x (fun i => y i + referenceUV_squareCellLift L (b-a))
    let Y₀ := referenceUV_mergeSourceProduct R₁ R₂
    let S₁ := referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x))
    let S₂ := referenceUV_liftSign (referenceUV_restoreLiftImages L (b,y))
    let d := referenceUV_squareCellLift L (b-a)
    have hc : referenceUV_wrapReanchor L j Y₀ = referenceUV_wrapReanchor L j X₀ ∧
        S₁*S₂*referenceUV_liftSign (referenceUV_wrapImages L j Y₀) =
          referenceUV_liftSign (referenceUV_wrapImages L j X₀) :=
      referenceUV_sourceProductRestoration_chart L he₁ he₂ j x y a b
    have hp := referenceUV_centerSourceProduct_wrap L j x y d
    change gp Y₀ * D (R₁,R₂) * (S₁*S₂) = gp (referenceUV_restoreSourceProduct j (x,y,d)) * C d
    rw [show D (R₁,R₂) = C d from hDrestore a b,
      signed Y₀, signed (referenceUV_restoreSourceProduct j (x,y,d)), hc.1, hp.1, hp.2]
    change (g (referenceUV_wrapReanchor L j X₀) * referenceUV_liftSign (referenceUV_wrapImages L j Y₀)) *
      C d * (S₁*S₂) = (g (referenceUV_wrapReanchor L j X₀) *
        referenceUV_liftSign (referenceUV_wrapImages L j X₀)) * C d
    rw [← hc.2]
    ring
  simp_rw [hcollapse]
  haveI : (volume : Measure T).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  simp_rw [integral_sub_right_eq_self F]
  rw [integral_const, measureReal_def, referenceUV_squareTorus_haarArea L hL,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Complex.real_smul]
  congr 1
  change (∫ d : T, H x y (referenceUV_squareCellLift L d)) = ∫ d, H x y d ∂m
  unfold m
  rw [← (referenceUV_squareCellLift_preserving L).map_eq]
  symm
  apply integral_map (referenceUV_squareCellLift_measurable L).aemeasurable
  exact ((hgp.comp ((referenceUV_restoreSourceProduct_measurable j).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul hCm).aestronglyMeasurable

set_option backward.isDefEq.respectTransparency false in
/-- The two Haar translations in the restored source product yield
one relative displacement and one area. Incoming pins hold almost
everywhere for the variations, so atoms on collision diagonals are
included in the identity. -/
theorem referenceUV_torusSourceProduct_eq_pinned_of_markedPins
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hm : ∀ᵐ x ∂μ.variation, x (.inr (Fin.last q₁)) = 0)
    (hn : ∀ᵐ y ∂ν.variation, y (.inr (Fin.last q₂)) = 0)
    (he₁ : Even f₁) (he₂ : Even f₂) :
    referenceUV_wrappedCoefficientReanchor L j
      (referenceUV_restoredSourceProduct L v (referenceUV_restoreCoefficient L μ)
        (referenceUV_restoreCoefficient L ν)) =
      (L^2 : ℝ) • referenceUV_torusSourceProductPinned L v j μ ν := by
  classical
  let T := ReferenceUVSquareTorus L
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let Z := (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let C := fun d => v (referenceUV_toSquareTorus L (-d))
  let D (p : X × Y) := v (referenceUV_toSquareTorus L
    (p.1 (.inr (Fin.last q₁)) - p.2 (.inr (Fin.last q₂))))
  let keep (p : X × Y) : Z := referenceUV_mergeSourceProduct p.1 p.2
  let μ' := referenceUV_restoreCoefficient L μ
  let ν' := referenceUV_restoreCoefficient L ν
  let τ := μ'.prod ν' B
  let ρ := (τ.withDensity D B).map keep
  haveI : IsFiniteMeasure μ'.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L μ)
  haveI : IsFiniteMeasure ν'.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L ν)
  haveI : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  haveI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hb (t : T) : ‖v t‖ ≤ K := hK t (Set.mem_univ t)
  have hDm : Measurable D := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    (((measurable_pi_apply _).comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_snd)))
  have hD : τ.Integrable D := Integrable.of_bound hDm.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun _ => hb _)
  have hCm : Measurable C := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp measurable_neg)
  have hC : Integrable C m := Integrable.of_bound hCm.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun _ => hb _)
  have hkeep : Measurable keep := referenceUV_mergeSourceProduct_measurable
  haveI : IsFiniteMeasure (τ.withDensity D B).variation := referenceUV_withComplexDensity_finiteVariation τ D hD
  haveI : IsFiniteMeasure ρ.variation := by unfold ρ; infer_instance
  let pinned := referenceUV_torusSourceProductPinned L v j μ ν
  haveI : IsFiniteMeasure pinned.variation := by
    haveI : IsFiniteMeasure (referenceUV_torusSourceProductOnChart L v j μ ν).variation :=
      referenceUV_joinCoefficients_finite μ ν m C hC _
    unfold pinned referenceUV_torusSourceProductPinned
    exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j _)
  haveI : IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor L j ρ).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j ρ)
  change referenceUV_wrappedCoefficientReanchor L j ρ = (L^2 : ℝ) • pinned
  ext A hA
  let g : Z → ℂ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have hg₁ : ∀ z, ‖g z‖ ≤ 1 := by intro z; by_cases hz : z ∈ A <;> simp [g, hz]
  let w := g ∘ referenceUV_wrapReanchor L j
  let gp := (referenceUV_positiveWrap L j).piecewise w (-w)
  have hwm : Measurable w := hg.comp (referenceUV_wrapReanchor_measurable L j)
  have hgp : Measurable gp := hwm.piecewise (referenceUV_positiveWrap_measurable L j) hwm.neg
  have hgp₁ (z : Z) : ‖gp z‖ ≤ 1 := by
    by_cases hz : z ∈ referenceUV_positiveWrap L j <;> simpa [gp, w, hz] using hg₁ (referenceUV_wrapReanchor L j z)
  have signed (z : Z) : gp z = g (referenceUV_wrapReanchor L j z) *
      referenceUV_liftSign (referenceUV_wrapImages L j z) := signedWrapTest_eq L j g z
  have hpair :
      (∫ᵛ z, g z ∂[B; referenceUV_wrappedCoefficientReanchor L j ρ]) =
        (L^2 : ℝ) • ∫ᵛ z, g z ∂[B; pinned] := by
    rw [referenceUV_wrappedCoefficientReanchor_complexPair L j ρ g hg 1 hg₁]
    change (∫ᵛ z, gp z ∂[B; ρ]) = _
    unfold ρ
    rw [referenceUV_pair_weightedPushforward τ D hD keep hkeep gp hgp 1 hgp₁]
    have htest (p : X × Y) : ‖gp (keep p) * D p‖ ≤ K := by
      rw [norm_mul]
      exact (mul_le_mul (hgp₁ _) (hb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    unfold τ μ' ν'
    rw [referenceUV_doubleRestoration_complexPair L μ ν (fun p => gp (keep p) * D p)
      ((hgp.comp hkeep).mul hDm) K htest]
    unfold pinned
    rw [referenceUV_torusSourceProductPinned_complexPair_of_integrable L v j μ ν g hg 1 hg₁ hC]
    let P (x : X) (y : Y) (d : ℝ × ℝ) :=
      gp (referenceUV_restoreSourceProduct j (x,y,d))
    let H (x : X) (y : Y) (d : ℝ × ℝ) := P x y d * C d
    have hin (x : X) (y : Y) :
        (∫ᵛ d, P x y d ∂[B; m.withDensityᵥ C]) = ∫ d, H x y d ∂m := by
      exact referenceUV_pair_withDensityᵥ m C hC (P x y)
        (hgp.comp ((referenceUV_restoreSourceProduct_measurable j).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))) 1
        (fun d => hgp₁ _)
    change _ = (L^2 : ℝ) • ∫ᵛ x, (∫ᵛ y, (∫ᵛ d, P x y d ∂[B; m.withDensityᵥ C])
      ∂[B; ν]) ∂[B; μ]
    simp_rw [hin]
    rw [Complex.real_smul]
    have hAreal (x : X) :
        ν.Integrable (fun y => ∫ d, H x y d ∂m) := by
      have hmH : Measurable (fun p : Y × (ℝ × ℝ) => H x p.1 p.2) :=
        ((hgp.comp (referenceUV_restoreSourceProduct_measurable j)).comp
          (measurable_const.prodMk measurable_id)).mul (hCm.comp measurable_snd)
      apply Integrable.of_bound hmH.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (K * m.real Set.univ)
      filter_upwards [] with y
      apply norm_integral_le_of_norm_le_const
      filter_upwards [] with d
      simp only [H, norm_mul]
      exact (mul_le_mul (hgp₁ _) (hb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hHmeas : Measurable (fun p : X × Y => ∫ d, H p.1 p.2 d ∂m) := by
      have h : Measurable (fun p : (X × Y) × (ℝ × ℝ) => H p.1.1 p.1.2 p.2) :=
        ((hgp.comp (referenceUV_restoreSourceProduct_measurable j)).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
              (hCm.comp measurable_snd)
      exact (h.stronglyMeasurable.integral_prod_right' (ν := m)).measurable
    have hμI : μ.Integrable (fun x => ∫ᵛ y, (∫ d, H x y d ∂m) ∂[B; ν]) := by
      apply Integrable.of_bound hHmeas.stronglyMeasurable.integral_vectorMeasure_prod_right'.aestronglyMeasurable
        (K * m.real Set.univ * ‖B‖ * ν.variation.real Set.univ)
      filter_upwards [] with x
      apply VectorMeasure.norm_integral_le_of_norm_le_const
      filter_upwards [] with y
      apply norm_integral_le_of_norm_le_const
      filter_upwards [] with d
      simp only [H, norm_mul]
      exact (mul_le_mul (hgp₁ _) (hb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← referenceUV_pair_const_mul μ _ hμI]
    apply VectorMeasure.integral_congr_ae
    filter_upwards [hm] with x hx
    rw [← referenceUV_pair_const_mul ν _ (hAreal x)]
    apply VectorMeasure.integral_congr_ae
    filter_upwards [hn] with y hy
    exact sourceProduct_translation_integral L hL v hv j x y hx hy he₁ he₂ g gp hgp signed
  rw [← VectorMeasure.integral_smul_vectorMeasure] at hpair
  simp only [g, VectorMeasure.integral_indicator_const _ hA, B, ContinuousLinearMap.mul_apply', one_mul] at hpair
  exact hpair

end TiltedIsing.Impl.RG
