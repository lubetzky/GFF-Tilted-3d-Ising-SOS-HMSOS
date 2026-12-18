-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticEstimate
import TiltedIsing.Impl.Reference.GMT20UVKineticPlanarMoments
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # The second momentum derivative of the resummed native planar series -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem norm_planar_test_le (μ : VectorMeasure (ℝ × ℝ) ℂ)
    (hW : Integrable (fun x : ℝ × ℝ => 1 + ‖x‖^2) μ.variation)
    (F : ℝ × ℝ → ℂ) (hF : Continuous F) (K : ℝ)
    (h : ∀ x, ‖F x‖ ≤ K * (1 + ‖x‖^2)) :
    ‖∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤
      K * ∫ x, (1 + ‖x‖^2) ∂μ.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [B]
  have hI : μ.Integrable F := (hW.const_mul K).mono' hF.aestronglyMeasurable
    (Eventually.of_forall h)
  calc
    _ ≤ ‖B‖ * ∫ x, ‖F x‖ ∂μ.variation := VectorMeasure.norm_integral_le_integral_norm
    _ ≤ ∫ x, ‖F x‖ ∂μ.variation := mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hB
    _ ≤ ∫ x, K * (1 + ‖x‖^2) ∂μ.variation := integral_mono hI.norm (hW.const_mul K) h
    _ = _ := integral_const_mul _ _

private theorem norm_phase_sub_le (p q x : ℝ × ℝ) :
    ‖twoPointFourierPhase p x - twoPointFourierPhase q x‖ ≤ ‖dot p x - dot q x‖ := by
  have h : twoPointFourierPhase p x - twoPointFourierPhase q x =
      twoPointFourierPhase q x * (Complex.exp (Complex.I * ((dot p x - dot q x : ℝ) : ℂ)) - 1) := by
    simp only [mul_sub, mul_one, twoPointFourierPhase]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul]
  simp only [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem norm_phase (q x : ℝ × ℝ) : ‖twoPointFourierPhase q x‖ = 1 := by
  simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_phase (q : ℝ × ℝ) : Continuous (twoPointFourierPhase q) := by
  unfold twoPointFourierPhase dot
  fun_prop

private theorem integrable_phase (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (q : ℝ × ℝ) : μ.Integrable (twoPointFourierPhase q) :=
  Integrable.of_bound (continuous_phase q).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_phase q x).le)

private theorem norm_fourier_le (μ : VectorMeasure (ℝ × ℝ) ℂ)
    (hW : Integrable (fun x : ℝ × ℝ => 1 + ‖x‖^2) μ.variation) (q : ℝ × ℝ) :
    ‖twoPointFourier μ q‖ ≤ ∫ x, (1 + ‖x‖^2) ∂μ.variation := by
  simpa only [twoPointFourier, one_mul] using
    norm_planar_test_le μ hW (twoPointFourierPhase q) (continuous_phase q) 1
      (fun x => by rw [norm_phase, one_mul]; exact le_add_of_nonneg_right (sq_nonneg _))

private theorem norm_fourier_axis_sub_le (μ : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hW : Integrable (fun x : ℝ × ℝ => 1 + ‖x‖^2) μ.variation) (t : ℝ) :
    ‖twoPointFourier μ (0, t) - twoPointFourier μ (0, 0)‖ ≤
      ‖t‖ * ∫ x, (1 + ‖x‖^2) ∂μ.variation := by
  unfold twoPointFourier
  rw [← VectorMeasure.integral_sub (integrable_phase μ _) (integrable_phase μ _)]
  refine norm_planar_test_le μ hW _ ((continuous_phase _).sub (continuous_phase _)) _ fun x => ?_
  refine (norm_phase_sub_le (0, t) (0, 0) x).trans ?_
  simp only [dot, zero_mul, zero_add, sub_zero, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_snd_le x).trans (by nlinarith [sq_nonneg (‖x‖ - 1)]))
    (norm_nonneg _)

private theorem norm_mesh_le (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hW : Integrable (fun x : ℝ × ℝ => 1 + ‖x‖^2) μ.variation) {L : ℝ} (hL : 0 < L) :
    ‖twoPointFourierMeshTwo L μ‖ ≤ ∫ x, (1 + ‖x‖^2) ∂μ.variation := by
  let E (n : ℤ × ℤ) := twoPointFourierPhase (adaptedMode L n)
  let F := (L / (4 * Real.pi)) • (E (0, 0) - E (0, -1) + (E (-1, 0) - E (-1, -1)))
  have he : (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = twoPointFourierMeshTwo L μ := by
    dsimp only [F]
    rw [VectorMeasure.integral_smul,
      VectorMeasure.integral_add ((integrable_phase μ _).sub (integrable_phase μ _))
        ((integrable_phase μ _).sub (integrable_phase μ _)),
      VectorMeasure.integral_sub (integrable_phase μ _) (integrable_phase μ _),
      VectorMeasure.integral_sub (integrable_phase μ _) (integrable_phase μ _)]
    unfold twoPointFourierMeshTwo twoPointFourier
    congr 1
    abel
  have hF : Continuous F := continuous_const.smul (((continuous_phase _).sub (continuous_phase _)).add
    ((continuous_phase _).sub (continuous_phase _)))
  rw [← he]
  suffices h : ∀ x, ‖F x‖ ≤ (1 : ℝ) * (1 + ‖x‖^2) by
    simpa only [one_mul] using norm_planar_test_le μ hW F hF 1 h
  intro x
  have hd (n : ℤ) : dot (adaptedMode L (n, 0)) x - dot (adaptedMode L (n, -1)) x =
      (2 * Real.pi / L) * x.2 := by simp [dot, adaptedMode]; ring
  have hb (n : ℤ) : ‖E (n, 0) x - E (n, -1) x‖ ≤ (2 * Real.pi / L) * ‖x‖ := by
    refine (norm_phase_sub_le _ _ x).trans ?_
    rw [hd, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / L)]
    exact mul_le_mul_of_nonneg_left (norm_snd_le x) (by positivity)
  simp only [F, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ L / (4 * Real.pi)), one_mul]
  calc
    _ ≤ (L / (4 * Real.pi)) * ((2 * Real.pi / L) * ‖x‖ + (2 * Real.pi / L) * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hb 0) (hb (-1)))) (by positivity)
    _ = ‖x‖ := by field_simp [hL.ne', Real.pi_ne_zero]; ring
    _ ≤ _ := by nlinarith [sq_nonneg (‖x‖ - 1)]

private theorem gmt20_planarFourierSeries_axisTwo
    (μ₁ μ₂ : ℕ → VectorMeasure (ℝ × ℝ) ℂ)
    (hfin : ∀ r, IsFiniteMeasure (μ₁ r).variation ∧ IsFiniteMeasure (μ₂ r).variation)
    (hW : ∀ r, Integrable (fun x : ℝ × ℝ => 1 + ‖x‖^2) (μ₁ r).variation ∧
      Integrable (fun x : ℝ × ℝ => 1 + ‖x‖^2) (μ₂ r).variation)
    (a : ℕ → ℂ) (B : ℕ → ℝ) (hB : Summable B)
    (hBound : ∀ r, ‖a r‖ * ((∫ x, (1 + ‖x‖^2) ∂(μ₁ r).variation) +
      (∫ x, (1 + ‖x‖^2) ∂(μ₂ r).variation)) ≤ B r) :
    let F (q : ℝ × ℝ) (r : ℕ) := a r * (twoPointFourier (μ₁ r) q - twoPointFourier (μ₂ r) (-q))
    let p (L : ℝ) (r : ℕ) := a r * (twoPointFourierMeshTwo L (μ₁ r) + twoPointFourierMeshTwo L (μ₂ r))
    let z (r : ℕ) := a r * (twoPointFourierFirstMomentTwo (μ₁ r) + twoPointFourierFirstMomentTwo (μ₂ r))
    (∀ q, Summable (F q)) ∧ HasDerivAt (fun t : ℝ => ∑' r, F (0, t) r) (∑' r, z r) 0 ∧
      Tendsto (fun L : ℝ => ∑' r, p L r) atTop (𝓝 (∑' r, z r)) := by
  intro F p z
  letI finiteFirst (r : ℕ) : IsFiniteMeasure (μ₁ r).variation := (hfin r).1
  letI finiteSecond (r : ℕ) : IsFiniteMeasure (μ₂ r).variation := (hfin r).2
  have ho (q : ℝ × ℝ) : Summable (F q) := hB.of_norm_bounded fun r => by
    simp only [F, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_fourier_le _ (hW r).1 _) (norm_fourier_le _ (hW r).2 _)))
      (norm_nonneg _)).trans (hBound r)
  have hi (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
      (h : Integrable (fun x : ℝ × ℝ => 1 + ‖x‖^2) μ.variation) :
      Integrable (fun x : ℝ × ℝ => ‖x‖^2) μ.variation :=
    h.mono' (continuous_norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith)
  have hD (r : ℕ) : HasDerivAt (fun t : ℝ => F (0, t) r) (z r) 0 := by
    have h₁ := twoPointFourier_hasDerivAt_axisTwo (μ₁ r) (hi _ (hW r).1)
    have h₂ := twoPointFourier_hasDerivAt_axisTwo (μ₂ r) (hi _ (hW r).2)
    have h₂' := (show HasDerivAt (fun t : ℝ => twoPointFourier (μ₂ r) (0, t)) _ (-0) by
      simpa only [neg_zero] using h₂).scomp 0 (hasDerivAt_neg (x := (0 : ℝ)))
    have h₂'' : HasDerivAt (fun t : ℝ => twoPointFourier (μ₂ r) (-(0, t)))
        (-twoPointFourierFirstMomentTwo (μ₂ r)) 0 := by
      simpa only [Function.comp_def, Prod.neg_mk, neg_zero, neg_smul, one_smul] using h₂'
    simpa only [F, z, Pi.sub_apply, sub_neg_eq_add] using (h₁.sub h₂'').const_mul (a r)
  refine ⟨ho, ?_, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope]
    have hDom : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ r, ‖slope (fun u : ℝ => F (0, u) r) 0 t‖ ≤ B r := by
      filter_upwards [self_mem_nhdsWithin] with t ht r
      have ht₀ : t ≠ 0 := mem_compl_singleton_iff.mp ht
      let m₁ := ∫ x, (1 + ‖x‖^2) ∂(μ₁ r).variation
      let m₂ := ∫ x, (1 + ‖x‖^2) ∂(μ₂ r).variation
      have hb₁ := norm_fourier_axis_sub_le (μ₁ r) (hW r).1 t
      have hb₂ := norm_fourier_axis_sub_le (μ₂ r) (hW r).2 (-t)
      rw [norm_neg] at hb₂
      have hdiff : ‖F (0, t) r - F (0, 0) r‖ ≤ ‖t‖ * (‖a r‖ * (m₁ + m₂)) := by
        simp only [F, Prod.neg_mk, neg_zero, ← mul_sub, sub_sub_sub_comm, norm_mul]
        calc
          _ ≤ ‖a r‖ * (‖t‖ * m₁ + ‖t‖ * m₂) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hb₁ hb₂)) (norm_nonneg _)
          _ = _ := by ring
      rw [slope, sub_zero, vsub_eq_sub, norm_smul, norm_inv]
      refine (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans ?_
      rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht₀), one_mul]
      exact hBound r
    have hT := tendsto_tsum_of_dominated_convergence hB (fun r => (hD r).tendsto_slope) hDom
    refine hT.congr (fun t => ?_)
    simp only [slope, sub_zero, vsub_eq_sub, ← (ho (0, t)).tsum_sub (ho (0, 0)), tsum_const_smul'']
  · apply tendsto_tsum_of_dominated_convergence hB
    · intro r
      exact ((twoPointFourierMeshTwo_tendsto_firstMoment (μ₁ r) (hi _ (hW r).1)).add
        (twoPointFourierMeshTwo_tendsto_firstMoment (μ₂ r) (hi _ (hW r).2))).const_mul (a r)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL r
      simp only [p, norm_mul]
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (norm_mesh_le _ (hW r).1 hL) (norm_mesh_le _ (hW r).2 hL)))
        (norm_nonneg _)).trans (hBound r)

/-- The real-period kinetic readout converges to the second momentum
partial derivative of the resummed native planar UV coefficient. The two
ordered labelings and the reflection in the second term fix its exterior sign. -/
theorem gmt20NativeUVWidthGaussian_gradTwo_tendsto_planarDerivative
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ),
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := gmt20NativeUVWidthGaussian w hw
      let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
      let b₁ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 0))
      let b₂ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 1))
      ∃ A : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ r β, Tendsto (fun N : ℕ => (A r β -
          referencePlanar_widthCoefficient (r := r + 1) w Fin.elim0 β 0 N (.inl 0)).variation univ)
          atTop (𝓝 0)) ∧
        ∀ g : ℂ, ‖g‖ < R →
          let a (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)
          let F (q : ℝ × ℝ) (r : ℕ) := a r * (twoPointFourier ((A r b₁).map D) q -
            twoPointFourier ((A r b₂).map D) (-q))
          let J := ∑' r, a r * (twoPointFourierFirstMomentTwo ((A r b₁).map D) +
            twoPointFourierFirstMomentTwo ((A r b₂).map D))
          (∀ q, Summable (F q)) ∧ HasDerivAt (fun t : ℝ => ∑' r, F (0, t) r) J 0 ∧
            Tendsto (fun L : ℝ => ((finiteLocalValues 2 L
              (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L)).grad 1).2) atTop (𝓝 J) := by
  obtain ⟨R,hR,H⟩ :=
    gmt20NativeUVWidthGaussian_gradTwo_sub_planarMesh_tendsto_zero α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  obtain ⟨γ,hγ,K,hK,hMom⟩ := gmt20UVPlanar_order_moments w hw
  let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
  refine ⟨min R ((γ/2) * P.discriminant),
    lt_min hR (mul_pos (div_pos hγ zero_lt_two) P.discriminant_pos'), ?_⟩
  intro P' v D b₁ b₂
  have hδ := P'.sqrtDisc_pos
  obtain ⟨A,hA,hT⟩ := H
  refine ⟨A,fun r β => (hA r β).2.2,?_⟩
  intro g hg a F J
  let μ₁ (r : ℕ) := (A r b₁).map D
  let μ₂ (r : ℕ) := (A r b₂).map D
  have hfin (r : ℕ) : IsFiniteMeasure (μ₁ r).variation ∧ IsFiniteMeasure (μ₂ r).variation := by
    have h (β : Fin 2 → Bool × Bool) : IsFiniteMeasure ((A r β).map D).variation := by
      letI finitePlanar : IsFiniteMeasure (A r β).variation := (hA r β).1
      infer_instance
    exact ⟨h b₁,h b₂⟩
  have hW (r : ℕ) (β : Fin 2 → Bool × Bool) := hMom r β (A r β) (hA r β).2.2
  let B (r : ℕ) := (2 * P'.sqrtDisc * K) * (1/2 : ℝ)^(r+1)
  have hB : Summable B := (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)))).mul_left _
  have hΔP' := P'.discriminant_pos'
  have hgγ : ‖g / (P'.discriminant : ℂ)‖ / γ ≤ 1/2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔP'.le, div_le_iff₀ hγ, div_le_iff₀ hΔP']
    exact (hg.trans_le (min_le_right _ _)).le.trans_eq (by ring)
  have hBound (r : ℕ) : ‖a r‖ * ((∫ x, (1 + ‖x‖^2) ∂(μ₁ r).variation) +
      (∫ x, (1 + ‖x‖^2) ∂(μ₂ r).variation)) ≤ B r := by
    calc
      _ ≤ ‖a r‖ * (K / γ^(r+1) + K / γ^(r+1)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hW r b₁).2 (hW r b₂).2) (norm_nonneg _)
      _ = (2 * P'.sqrtDisc * K) * (‖g / (P'.discriminant : ℂ)‖ / γ)^(r+1) := by
        dsimp only [a]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hgγ _) (by positivity)
  obtain ⟨hF,hJ,hMesh⟩ := gmt20_planarFourierSeries_axisTwo μ₁ μ₂ hfin
    (fun r => ⟨(hW r b₁).1,(hW r b₂).1⟩) a B hB hBound
  refine ⟨hF,hJ,?_⟩
  let p (L : ℝ) := ∑' r, a r * (twoPointFourierMeshTwo L (μ₁ r) + twoPointFourierMeshTwo L (μ₂ r))
  let native (L : ℝ) := ((finiteLocalValues 2 L
    (gmt20NativeUVRestart P' gmt20ProjectNativeUVProfile 2 v g L)).grad 1).2
  have hMatch : Tendsto (fun L => native L - p L) atTop (𝓝 0) :=
    hT g (hg.trans_le (min_le_left _ _))
  have hMesh' : Tendsto p atTop (𝓝 J) := hMesh
  have hh := hMatch.add hMesh'
  simpa only [sub_add_cancel, zero_add] using hh

end TiltedIsing.Impl.Reference

