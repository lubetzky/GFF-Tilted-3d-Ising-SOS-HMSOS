-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedProductLift
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPlaneTight
import all TiltedIsing.Impl.Reference.NativeUVInputCompactGaussianImages
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Tactic

/-! # The smoothed scalar at fixed cutoff has the same plane limit -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem planeGaussian_variation_tight {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let ρ (w : Icc a b) := volume.withDensityᵥ (referencePlanar_widthPotential w)
    (∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ w, (ρ w).variation univ ≤ B) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℕ, ∀ w, (ρ w).variation (Metric.closedBall 0 R)ᶜ ≤ η := by
  intro ρ
  have hb := ha.trans_le hab
  let F (x : ℝ × ℝ) := ((a^2)⁻¹*Real.pi⁻¹*Real.exp 1)*
    ((1+‖x‖)^2*Real.exp (-Real.sqrt b⁻¹*Real.sqrt ‖x‖))
  have hF : Integrable F volume :=
    (referenceUV_planar_weight_integrable (Real.sqrt b⁻¹) (by positivity)).const_mul _
  let ν := volume.withDensity (fun x => ENNReal.ofReal (F x))
  haveI finiteν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by unfold F; positivity)).1 hF.hasFiniteIntegral
  have hdom (w : Icc a b) : (ρ w).variation ≤ ν := by
    have hi := referencePlanar_widthPotential_integrable w.val (ha.trans_le w.property.1).ne'
    rw [Measure.variation_withDensityᵥ hi]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    change ‖referencePlanar_widthPotential w.val x‖ₑ ≤ ENNReal.ofReal (F x)
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have H := widthPotential_decay ha hb w.property.1 w.property.2 x
    rw [Real.sqrt_mul (inv_nonneg.mpr hb.le)] at H
    refine H.trans ?_
    unfold F
    gcongr
    rw [neg_mul]
    exact le_mul_of_one_le_left (Real.exp_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  refine ⟨⟨ν univ, measure_ne_top _ _,fun w => hdom w univ⟩,?_⟩
  intro η hη
  let S (n : ℕ) := (Metric.closedBall (0 : ℝ × ℝ) (n : ℝ))ᶜ
  have he : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_ge ‖x‖
    exact (mem_iInter.mp hx n) (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hn)
  have hlim : Tendsto (fun n => ν (S n)) atTop (𝓝 0) := by
    have H := tendsto_measure_iInter_atTop (μ := ν)
      (fun n => Metric.isClosed_closedBall.measurableSet.compl.nullMeasurableSet)
      (show Antitone S from fun i j hij =>
        compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by exact_mod_cast hij)))
      ⟨0, measure_ne_top _ _⟩
    change Tendsto (fun n => ν (S n)) atTop (𝓝 (ν (⋂ n, S n))) at H
    rwa [he, measure_empty] at H
  obtain ⟨R,hR⟩ := (hlim.eventually (Iio_mem_nhds hη)).exists
  exact ⟨R,fun w => (hdom w (S R)).trans hR.le⟩

private theorem lift_eq_of_small_norm (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (x : ℝ × ℝ) (hx : ‖x‖ ≤ L/4) :
    referenceUV_squareCellLift L (referenceUV_toSquareTorus L x) = x := by
  have hc (u : ℝ) (hu : |u| ≤ L/4) :
      ((AddCircle.equivIoc (p := L) (-L/2) (u : AddCircle L)).val) = u := by
    have hmem : u ∈ Set.Ioc (-L/2) (-L/2+L) := by
      obtain ⟨hl, hr⟩ := abs_le.mp hu
      exact ⟨by linarith, by linarith⟩
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := L) hmem)
  have h₁ : |x.1| ≤ L/4 :=
    (by simpa only [Real.norm_eq_abs] using norm_fst_le x : |x.1| ≤ ‖x‖).trans hx
  have h₂ : |x.2| ≤ L/4 :=
    (by simpa only [Real.norm_eq_abs] using norm_snd_le x : |x.2| ≤ ‖x‖).trans hx
  exact Prod.ext (hc x.1 h₁) (hc x.2 h₂)

/-- The planar smoothed quadratic coefficient is the signed product
pushed forward by the relative source displacement plus the
independent Gaussian displacement. -/
noncomputable def nativeUVC3TopPlaneSmoothed (t : NativeUVC3TopDilation) (w : ℝ)
    (M r : ℕ) (χ : Fin 2 → Bool) : VectorMeasure (ℝ × ℝ) ℂ :=
  let P := nativeUVC3TopPlaneCoefficient (r := r) t w 0 M χ Fin.elim0 (.inr 1)
  let ρ := volume.withDensityᵥ (referencePlanar_widthPotential w)
  (P.prod ρ (ContinuousLinearMap.mul ℝ ℂ)).map (fun p => p.1 (.inr 1)-p.1 (.inr 0)+p.2)

/-- At fixed cutoff and coupling order, the smoothed quadratic converges
in total variation, uniformly over any compact positive width interval. -/
theorem nativeUVC3TopSmoothed_volume_on_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : NativeUVC3TopDilation) (M r : ℕ) (χ : Fin 2 → Bool) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), L₀ ≤ L →
      ∀ (w : ℝ) (hw : w ∈ Icc a b),
        VectorMeasure.etvDist (nativeUVC3TopSmoothed L w hL (ha.trans_le hw.1) t M r χ)
          (nativeUVC3TopPlaneSmoothed t w M r χ) < η := by
  intro η hη
  let X := (Fin 0 ⊕ Fin 2) → ℝ × ℝ
  let Y := ℝ × ℝ
  let vertices : Nonempty (Fin (r+2)) := ⟨⟨0,by omega⟩⟩
  let P (w : Icc a b) : VectorMeasure X ℂ :=
    nativeUVC3TopPlaneCoefficient (r := r) t w 0 M χ Fin.elim0 (.inr 1)
  let ρ (w : Icc a b) : VectorMeasure Y ℂ := volume.withDensityᵥ (referencePlanar_widthPotential w)
  let B := ContinuousLinearMap.mul ℝ ℂ
  obtain ⟨⟨C,hC,hP⟩,hTail⟩ := nativeUVC3TopPlaneCoefficient_variation_tight_on_interval
    (r := r) ha hab t 0 M (by omega) χ Fin.elim0 (.inr 1)
  obtain ⟨⟨G,hG,hρ⟩,hGTail⟩ := planeGaussian_variation_tight ha hab
  let A := 1+‖B‖ₑ*(C+G)
  have hAf : A ≠ ⊤ := by unfold A; finiteness
  have hA : A ≠ 0 := by unfold A; positivity
  let e := min η 1
  have he : 0 < e := lt_min hη zero_lt_one
  have hef : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let δ := e/(4*A)
  have hδ : 0 < δ := ENNReal.div_pos_iff.mpr ⟨he.ne',ENNReal.mul_ne_top (by norm_num) hAf⟩
  obtain ⟨R,hR⟩ := hTail δ hδ
  obtain ⟨S,hS⟩ := hGTail δ hδ
  obtain ⟨L₁,hL₁⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r)
    ha hab t 0 M (by omega) χ Fin.elim0 (.inr 1) δ hδ
  obtain ⟨_,_,_,_,_,_,hV⟩ := nativeUVTorusPotential_uniformBounds_on_interval a b 0 ha hab le_rfl
  refine ⟨max (max 1 b) (max (4*(2*(R : ℝ)+S)) L₁),?_⟩
  intro L _ hL hside w hw
  let W : VectorMeasure X ℂ := nativeUVC3TopCoefficient L w hL (ha.trans_le hw.1) t 0 M r χ Fin.elim0 (.inr 1)
  let x : Icc a b := ⟨w,hw⟩
  have hbL : b ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hside)
  have hL' := (le_max_left _ _ : (1 : ℝ) ≤ max 1 b).trans ((le_max_left _ _).trans hside)
  have hv := hV w hw.1 hw.2 L hL hL'
  letI finiteW : IsFiniteMeasure W.variation := topCoefficient_finiteVariation
    L hL w (ha.trans_le hw.1) hv.continuous t 0 M χ Fin.elim0 (.inr 1)
  letI finiteP : IsFiniteMeasure (P x).variation := ⟨(hP x).trans_lt hC.lt_top⟩
  letI finiteρ : IsFiniteMeasure (ρ x).variation := ⟨(hρ x).trans_lt hG.lt_top⟩
  let F (p : X × Y) := p.1 (.inr 1)-p.1 (.inr 0)+p.2
  let wrap (p : X × Y) := referenceUV_squareCellLift L (referenceUV_toSquareTorus L (F p))
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hwrap : Measurable wrap := (referenceUV_squareCellLift_measurable L).comp
    ((referenceUV_toSquareTorus_measurable L).comp hF)
  let coreX := Metric.closedBall (0 : X) (R : ℝ)
  let coreY := Metric.closedBall (0 : Y) (S : ℝ)
  let core := coreX ×ˢ coreY
  have hcore : MeasurableSet core := Metric.isClosed_closedBall.measurableSet.prod
    Metric.isClosed_closedBall.measurableSet
  have hagree : core.EqOn wrap F := by
    intro p hp
    have hX : ‖p.1‖ ≤ R := by simpa only [coreX, Metric.mem_closedBall, dist_zero_right] using hp.1
    have hY : ‖p.2‖ ≤ S := by simpa only [coreY, Metric.mem_closedBall, dist_zero_right] using hp.2
    have hL' : 4*(2*(R : ℝ)+S) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hside)
    apply lift_eq_of_small_norm L hL
    exact (norm_add_le _ _).trans (by
      have h₀ := (norm_le_pi_norm p.1 (.inr 0)).trans hX
      have h₁ := (norm_le_pi_norm p.1 (.inr 1)).trans hX
      linarith [norm_sub_le (p.1 (.inr 1)) (p.1 (.inr 0))])
  have htail : ((P x).prod (ρ x) B).variation coreᶜ ≤ A*δ := by
    have hc : coreᶜ = coreXᶜ ×ˢ univ ∪ univ ×ˢ coreYᶜ := by
      ext p
      simp only [core, mem_compl_iff, mem_prod, mem_union, mem_univ, and_true, true_and, not_and_or]
    refine (VectorMeasure.variation_prod_le coreᶜ).trans ?_
    rw [Measure.smul_apply, smul_eq_mul, hc]
    refine (mul_le_mul' le_rfl (measure_union_le _ _)).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod]
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hR x) (hρ x))
      (mul_le_mul' (hP x) (hS x)))).trans ?_
    calc
      _ = (‖B‖ₑ*(C+G))*δ := by ring
      _ ≤ _ := mul_le_mul' (le_add_left le_rfl) le_rfl
  have hcoeff : VectorMeasure.etvDist W (P x) ≤ δ := by
    rw [VectorMeasure.etvDist_comm]
    exact (hL₁ L hL ((le_max_right _ _).trans ((le_max_right _ _).trans hside)) w hw).le
  have hprod := nativeUV_prod_etvDist_le W (P x) (ρ x) (ρ x)
  simp only [VectorMeasure.etvDist_self, mul_zero, add_zero] at hprod
  have hmap : VectorMeasure.etvDist ((W.prod (ρ x) B).map wrap)
      (((P x).prod (ρ x) B).map wrap) ≤ A*δ := by
    refine (le_trans ?_ hprod).trans ?_
    · unfold VectorMeasure.etvDist
      change (VectorMeasure.mapGm wrap (W.prod (ρ x) B) -
        VectorMeasure.mapGm wrap ((P x).prod (ρ x) B)).variation univ ≤ _
      rw [← map_sub]
      refine (VectorMeasure.variation_map_le univ).trans_eq ?_
      rw [Measure.map_apply hwrap MeasurableSet.univ, preimage_univ]
    · refine (mul_le_mul' le_rfl (mul_le_mul' hcoeff (hρ x))).trans ?_
      calc
        _ = (‖B‖ₑ*G)*δ := by ring
        _ ≤ _ := mul_le_mul'
          ((mul_le_mul' le_rfl (le_add_left le_rfl)).trans (le_add_left le_rfl)) le_rfl
  rw [nativeUVC3TopSmoothed_eq_foldedProduct L w hL (ha.trans_le hw.1) (hw.2.trans hbL)
    t M r χ hv.continuous hv.even]
  change VectorMeasure.etvDist ((W.prod (ρ x) B).map wrap) (((P x).prod (ρ x) B).map F) < η
  refine ((VectorMeasure.etvDist_triangle _ (((P x).prod (ρ x) B).map wrap) _).trans
    (add_le_add hmap ((nativeUV_map_etvDist_le_of_eqOn ((P x).prod (ρ x) B) wrap F hwrap hF core
      hcore hagree).trans (mul_le_mul' le_rfl htail)))).trans_lt ?_
  have hd : A*δ = e/4 := by
    unfold δ
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hA)]
    rw [show A*(e*(4⁻¹*A⁻¹)) = (A*A⁻¹)*(e*4⁻¹) by ring,
      ENNReal.mul_inv_cancel hA hAf, one_mul, div_eq_mul_inv]
  rw [hd]
  apply lt_of_lt_of_le _ (min_le_left _ _ : e ≤ η)
  have hh : e/4+2*(e/4) = (3/4 : ℝ≥0∞)*e := by simp only [div_eq_mul_inv]; ring
  rw [hh]
  have hthree : ((3/4 : ℝ≥0∞)).toReal = 3/4 := by norm_num [ENNReal.toReal_div]
  have hposE : 0 < e.toReal := ENNReal.toReal_pos he.ne' hef
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by finiteness) hef) hef).mp
  rw [ENNReal.toReal_mul, hthree]
  linarith

end TiltedIsing.Impl.Reference
