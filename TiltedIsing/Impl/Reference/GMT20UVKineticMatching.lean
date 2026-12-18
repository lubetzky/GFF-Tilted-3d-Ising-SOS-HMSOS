-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticWrap
public import TiltedIsing.Impl.RG.ReferencePlanarMatchingGeometric
import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
import Mathlib.Tactic

/-! # Matching the quadratic Fourier mesh at a fixed coupling order -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem variation_tendsto_zero_of_geometric {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (U : ℕ → VectorMeasure X ℂ) (A : ℝ)
    (h : ∀ N, (μ-U N).variation univ ≤ ENNReal.ofReal (A * (3/4 : ℝ)^N)) :
    Tendsto (fun N => (μ-U N).variation univ) atTop (𝓝 0) := by
  have hg : Tendsto (fun N : ℕ => A * (3/4 : ℝ)^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ))
        (by norm_num : (3/4 : ℝ) < 1)).const_mul A
  have hg' : Tendsto (fun N : ℕ => ENNReal.ofReal (A * (3/4 : ℝ)^N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg' (fun _ => zero_le) h

private theorem eq_of_variationCutoffLimit {X : Type*} [MeasurableSpace X]
    (P Q : VectorMeasure X ℂ) (U : ℕ → VectorMeasure X ℂ)
    (hP : Tendsto (fun N => (P-U N).variation univ) atTop (𝓝 0))
    (hQ : Tendsto (fun N => (Q-U N).variation univ) atTop (𝓝 0)) :
    P = Q := by
  have h (N : ℕ) : (P-Q).variation univ ≤ (P-U N).variation univ + (Q-U N).variation univ := by
    rw [show P-Q = (P-U N)-(Q-U N) by abel, ← Measure.add_apply]
    exact Measure.le_iff'.mp VectorMeasure.variation_sub_le univ
  have hz : (P-Q).variation univ = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [zero_add] using hP.add hQ)
      (Eventually.of_forall h)) bot_le
  apply sub_eq_zero.mp
  apply VectorMeasure.variation_eq_zero.mp
  ext S hS
  change (P-Q).variation S = 0
  exact measure_mono_null (subset_univ _) hz

private theorem variation_univ_le_weight {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (W : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ W x) :
    μ.variation univ ≤ ∫⁻ x, W x ∂μ.variation := by
  rw [← lintegral_one]
  exact lintegral_mono hw

private theorem planar_secondMoment_of_weight {I : Type*} [Fintype I] [Nonempty I]
    (a b : I) (κ : ℝ) (hκ : 0 ≤ κ) (P : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hW : (∫⁻ x, referencePlanar_steinerWeight κ x ∂P.variation) ≠ ⊤) :
    Integrable (fun z : ℝ × ℝ => ‖z‖^2) (P.map (fun x => x b-x a)).variation := by
  let D : (I → ℝ × ℝ) → ℝ × ℝ := fun x => x b-x a
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hC : Continuous (fun z : ℝ × ℝ => ‖z‖^2) := continuous_norm.pow 2
  refine ⟨hC.aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (‖z‖^2)) :=
    (ENNReal.continuous_ofReal.comp hC).measurable
  rw [lintegral_map hm hD]
  refine (lintegral_mono fun x => ?_).trans_lt (lt_top_iff_ne_top.mpr hW)
  let X := Finset.univ.image x
  have hX : X.Nonempty := Finset.univ_nonempty.image x
  have hb : ‖D x‖ ≤ Metric.diam (X : Set (ℝ × ℝ)) := by
    change ‖x b-x a‖ ≤ _
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  rw [referencePlanar_steinerWeight]
  apply ENNReal.ofReal_le_ofReal
  change ‖D x‖ ^ 2 ≤ referenceUV_steinerWeight κ X
  unfold referenceUV_steinerWeight
  exact (pow_le_pow_left₀ (norm_nonneg _) (hb.trans (by linarith)) 2).trans
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg X hX])))

private theorem ennreal_tendsto_zero_of_geo (a : ℕ → ℝ≥0∞)
    (C θ : ℝ≥0∞) (hC : C ≠ ⊤) (hθ : θ < 1) (ha : ∀ N, a N ≤ C*θ^N) :
    Tendsto a atTop (𝓝 0) := by
  have hGeo : Tendsto (fun N : ℕ => C*θ^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGeo (fun _ => zero_le) ha

private theorem planarCutoffLimit_properties
    (P : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (P₀ : ℕ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ : ℝ) (hκ : 0 ≤ κ) (A C θ : ℝ≥0∞)
    (hA : A ≠ ⊤) (hC : C ≠ ⊤) (hθ : θ < 1)
    (hW : (∫⁻ x, referencePlanar_steinerWeight κ x ∂P.variation) ≤ A)
    (hCut : ∀ N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(P-P₀ N).variation) ≤ C*θ^N) :
    IsFiniteMeasure P.variation ∧
      Integrable (fun x : ℝ × ℝ => ‖x‖^2)
        (P.map (fun x => x (.inl 1) - x (.inl 0))).variation ∧
      Tendsto (fun N => (P-P₀ N).variation univ) atTop (𝓝 0) := by
  let anchor : Nonempty (Fin 2 ⊕ Fin 0) := ⟨.inl 0⟩
  let W := referencePlanar_steinerWeight (I := Fin 2 ⊕ Fin 0) κ
  have hW₁ : ∀ x, 1 ≤ W x := referencePlanar_steinerWeight_one_le κ hκ
  have hfin : (∫⁻ x, W x ∂P.variation) ≠ ⊤ := ne_top_of_le_ne_top hA hW
  have hPvar : P.variation univ ≤ ∫⁻ x, W x ∂P.variation :=
    variation_univ_le_weight P W hW₁
  have hPfin : IsFiniteMeasure P.variation :=
    ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hfin hPvar)⟩
  have hMom := planar_secondMoment_of_weight (I := Fin 2 ⊕ Fin 0) (.inl 0) (.inl 1) κ hκ P hfin
  have hVar (N : ℕ) : (P-P₀ N).variation univ ≤ C*θ^N :=
    (variation_univ_le_weight (P-P₀ N) W hW₁).trans (hCut N)
  exact ⟨hPfin, hMom, ennreal_tendsto_zero_of_geo (fun N => (P-P₀ N).variation univ) C θ hC hθ hVar⟩

private theorem gaussianPlanarCoefficient
    (w : ℝ) (hw : 0 < w) (r : ℕ) (α : Fin 2 → Bool × Bool) :
    let j : Fin 2 ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by decide⟩
    let D := fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1) - x (.inl 0)
    let P₀ (N : ℕ) := referencePlanar_widthCoefficient (r := r) w Fin.elim0 α 0 N j
    ∃ P : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
      IsFiniteMeasure P.variation ∧
      Integrable (fun x : ℝ × ℝ => ‖x‖^2) (P.map D).variation ∧
      Tendsto (fun N => (P-P₀ N).variation univ) atTop (𝓝 0) := by
  let ε := (64 * Real.sqrt 1000)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp only [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    ring_nf
    exact le_rfl
  obtain ⟨κ, ρ, γP, BP, hκ, hρ, hγP, hBP, HP⟩ :=
    referencePlanar_widthEndpointCoefficient_limit w hw ε hε hsmall
  intro j D P₀
  let anchor : Nonempty (Fin 2 ⊕ Fin 0) := ⟨j⟩
  have hf : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ) := by decide
  obtain ⟨P, hPW, hPC⟩ := HP 2 0 hf r Fin.elim0 α
  let U := ((ENNReal.ofReal γP)^r * (ENNReal.ofReal ε⁻¹)^2)⁻¹
  let G : ℝ≥0∞ := (1-3/4)⁻¹
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    rw [show (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4 : ℝ) by norm_num [ENNReal.ofReal_div_of_pos]]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
  have hU : U ≠ ⊤ := by
    unfold U
    apply ENNReal.inv_ne_top.mpr
    exact mul_ne_zero
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hγP)))
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε))))
  have hG : G ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
  have h2B : (2 : ℝ≥0∞) * BP ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hBP
  have hPW' : (∫⁻ x, referencePlanar_steinerWeight κ x ∂P.variation) ≤ (BP + 2*BP*G)*U := by
    simpa only [pow_zero, mul_one] using hPW
  have hCa : (BP + 2*BP*G)*U ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hBP, ENNReal.mul_ne_top h2B hG⟩) hU
  have hCb : 2*BP*U*G ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top h2B hU) hG
  have hPc (N : ℕ) :
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(P-P₀ N).variation) ≤
        (2*BP*U)*G*(3/4 : ℝ≥0∞)^N := by
    have h : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(P-P₀ N).variation) ≤
        (2*BP*U)*(3/4 : ℝ≥0∞)^N*G := by
      simpa only [pow_zero, mul_one] using hPC N
    exact h.trans_eq (mul_right_comm _ _ _)
  exact ⟨P, planarCutoffLimit_properties P P₀ κ hκ.le _ _ _ hCa hCb hθ hPW' hPc⟩

/-- Each positive coupling order has one planar UV limit for all large
real periods. The mesh error against its Fourier transform has an
order-geometric prefactor times the period and a stretched exponential. -/
theorem gmt20UVMatchingFourierMesh_order
    (w : ℝ) (hw : 0 < w) :
    ∃ γ > 0, ∃ d > 0, ∃ B ≥ 0, ∀ (r : ℕ) (hr : 0 < r) (α : Fin 2 → Bool × Bool),
    let j : Fin 2 ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by decide⟩
    let D := fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1) - x (.inl 0)
    let P₀ (N : ℕ) := referencePlanar_widthCoefficient (r := r) w Fin.elim0 α 0 N j
    ∃ P : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
      IsFiniteMeasure P.variation ∧
      Integrable (fun x : ℝ × ℝ => ‖x‖^2) (P.map D).variation ∧
      Tendsto (fun N => (P-P₀ N).variation univ) atTop (𝓝 0) ∧
      ∀ (R : ℝ) (hR : 0 < R), 1 ≤ R → 1 ≤ w*R →
        let L := w*R
        let hL := mul_pos hw hR
        letI period : Fact (0 < L) := ⟨hL⟩
        let v := referencePlanar_widthTorusPotential R w hR hw
        let T₀ (N : ℕ) := referenceUV_torusCoefficient (r := r) L hL v Fin.elim0 α N 0 N j
        ∃ T : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
          IsFiniteMeasure T.variation ∧
          Tendsto (fun N => (T-T₀ N).variation univ) atTop (𝓝 0) ∧
          ‖twoPointFourierMeshTwo L (T.map D) - twoPointFourierMeshTwo L (P.map D)‖ ≤
            (L / Real.pi) * ((B / γ^r) * Real.exp (-d * √L)) := by
  obtain ⟨δ, hδ, d, hd, γ, hγ, ξ, hξ, A, hA, B, hB, H⟩ :=
    referencePlanar_p115_matchingCoefficient_geometricBounds w hw 1 zero_lt_one
  refine ⟨γ,hγ,d,hd,B / ξ⁻¹^2,by positivity,?_⟩
  intro r hr α j D P₀
  let order : Nonempty (Fin (r+0)) := ⟨⟨0, by simpa using hr⟩⟩
  let anchor : Nonempty (Fin 2 ⊕ Fin 0) := ⟨j⟩
  have hf : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ) := by decide
  obtain ⟨P,hPfin,hPM,hPlim⟩ := gaussianPlanarCoefficient w hw r α
  refine ⟨P,hPfin,hPM,hPlim,?_⟩
  intro R hR hR₁ hL₁ L hL v T₀
  let period : Fact (0 < L) := ⟨hL⟩
  obtain ⟨T,Q,hCut,hWrap⟩ := H r 2 hf R hR hR₁ hL₁ hL₁ α
  let C := A / (γ^r * ξ⁻¹^2)
  have hT (N : ℕ) : (T-T₀ N).variation univ ≤ ENNReal.ofReal (C*(3/4 : ℝ)^N) := by
    refine (variation_univ_le_weight _ _ (referenceUV_torusSteinerWeight_one_le L δ hδ.le)).trans ?_
    have h := (le_add_right le_rfl : _ ≤ _ + _).trans (hCut N)
    simpa only [one_mul, one_smul] using h
  have hQ (N : ℕ) : (Q-P₀ N).variation univ ≤ ENNReal.ofReal (C*(3/4 : ℝ)^N) := by
    rw [← neg_sub, VectorMeasure.variation_neg]
    refine (variation_univ_le_weight _ _ (referencePlanar_steinerWeight_one_le δ hδ.le)).trans ?_
    exact (le_add_left le_rfl).trans (hCut N)
  have hQP : Q = P :=
    eq_of_variationCutoffLimit Q P P₀ (variation_tendsto_zero_of_geometric Q P₀ C hQ) hPlim
  subst Q
  have hTf : IsFiniteMeasure (T-T₀ 0).variation :=
    ⟨(hT 0).trans_lt ENNReal.ofReal_lt_top⟩
  have hT₀f : IsFiniteMeasure (T₀ 0).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v Fin.elim0 α 0 0 0 j
  have hTfin : IsFiniteMeasure T.variation := by
    have hd := VectorMeasure.variation_add_le (μ := T-T₀ 0) (ν := T₀ 0)
    rw [sub_add_cancel] at hd
    exact isFiniteMeasure_of_le _ hd
  refine ⟨T,hTfin,variation_tendsto_zero_of_geometric T T₀ C hT,?_⟩
  have hb : (T - referenceUV_wrappedCoefficientReanchor L j P).variation univ ≤
      ENNReal.ofReal ((B/(γ^r * ξ⁻¹^2)) * Real.exp (-d*√L)) := by
    refine (variation_univ_le_weight _ _ (referenceUV_torusSteinerWeight_one_le L δ hδ.le)).trans ?_
    simpa only [one_mul, one_smul] using hWrap
  refine (norm_twoPointFourierMeshTwo_sub_planar_le_wrappedVariation L hL j T P).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hb'
  simpa only [Measure.real_def, div_div, mul_comm (ξ⁻¹^2)] using hb'

end TiltedIsing.Impl.Reference.GMT20Parameters

