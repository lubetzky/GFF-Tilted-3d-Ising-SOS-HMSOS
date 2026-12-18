-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSourceCarry
public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import TiltedIsing.Impl.RG.ReferenceUVContinuumBBF
import Mathlib.Tactic

/-! # A planar self-contraction into the centered bilinear -/

public section

open MeasureTheory
open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem bilinearWeight_half_le {I : Type*} [Fintype I]
    {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (keep : Fin 2 ⊕ Fin 1 → I) (x : I → ℝ × ℝ) :
    continuumSourceRemainderWeight κ (s / 2) (k := 0) (x ∘ keep) ≤
      ENNReal.ofReal (((κ * (1 - √(1 / 2 : ℝ))) ^ 2)⁻¹) *
        ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => s • x i)) := by
  classical
  let X := Finset.univ.image (fun i => s • x i)
  let Y := Finset.univ.image (fun i => s • x (keep i))
  let E : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
    (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) (1 / 2) (by norm_num)).toEquiv
  let Z := Y.map E.toEmbedding
  let ℓ := referenceUV_steinerLength X
  let d := ‖x (keep (.inl 0)) - x (keep (.inr 0))‖ + ‖x (keep (.inl 1)) - x (keep (.inr 0))‖
  let m := κ * (1 - √(1 / 2 : ℝ))
  have hY : Y.Nonempty := Finset.univ_nonempty.image _
  have hYX : Y ⊆ X := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (keep i))
  have hX : X.Nonempty := hY.mono hYX
  have hE (u v : ℝ × ℝ) : dist (E u) (E v) = (1 / 2 : ℝ) * dist u v := by
    change dist ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • v) = _
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hZ : Z = Finset.univ.image (fun i => (s / 2) • x (keep i)) := by
    ext y
    simp only [Z, Y, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      change (s / 2) • x (keep i) = (1 / 2 : ℝ) • (s • x (keep i))
      rw [smul_smul]
      congr 1
      ring
    · rintro ⟨i, rfl⟩
      refine ⟨s • x (keep i), ⟨i, rfl⟩, ?_⟩
      change (1 / 2 : ℝ) • (s • x (keep i)) = _
      rw [smul_smul]
      congr 1
      ring
  have hlen : referenceUV_steinerLength Z ≤ √(1 / 2 : ℝ) * ℓ :=
    (referenceUV_steinerLength_map_le E (1/2) (by norm_num) (fun u v => (hE u v).le) Y hY).trans
      (mul_le_mul_of_nonneg_left (referenceUV_steinerLength_mono hX hYX) (Real.sqrt_nonneg _))
  have hdiam : Metric.diam (Z : Set (ℝ × ℝ)) ≤ Metric.diam (X : Set (ℝ × ℝ)) := by
    dsimp only [Z]
    rw [Finset.coe_map]
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    change dist (E u) (E v) ≤ _
    rw [hE]
    exact (mul_le_of_le_one_left dist_nonneg (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
      (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded (hYX hu) (hYX hv))
  have hdist (i : Fin 2) : s * ‖x (keep (.inl i)) - x (keep (.inr 0))‖ ≤ ℓ ^ 2 := by
    rw [← Real.norm_of_nonneg hs.le, ← norm_smul, smul_sub, ← dist_eq_norm,
      ← Real.sq_sqrt dist_nonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (referenceUV_sqrt_dist_le_steinerLength
        (Finset.mem_image_of_mem (fun j => s • x j) (Finset.mem_univ (keep (.inl i))))
        (Finset.mem_image_of_mem (fun j => s • x j) (Finset.mem_univ (keep (.inr 0))))) _
  have hsqrt : √(1 / 2 : ℝ) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm : 0 < m := mul_pos hκ (sub_pos.mpr hsqrt)
  have hlen₀ : 0 ≤ ℓ := referenceUV_steinerLength_nonneg X hX
  have hd : (s / 2) * d ≤ (m ^ 2)⁻¹ * Real.exp (2 * m * ℓ) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hmoment : (s / 2) * d ≤ ℓ ^ 2 := by dsimp [d]; linarith [hdist 0, hdist 1]
    calc
      _ ≤ ℓ ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_right hmoment (sq_nonneg m)
      _ ≤ 1 + 2 * m * ℓ + (2 * m * ℓ) ^ 2 / 2 := by
        have h : 0 ≤ 2 * m * ℓ := by positivity
        nlinarith only [h, sq_nonneg (m * ℓ)]
      _ ≤ _ := Real.quadratic_le_exp_of_nonneg (by positivity)
  have hspatial : referenceUV_steinerWeight κ Z ≤
      (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 * Real.exp (2 * κ * (√(1 / 2 : ℝ) * ℓ)) := by
    unfold referenceUV_steinerWeight
    gcongr
  simp only [continuumSourceRemainderWeight, pow_zero, ENNReal.ofReal_one, one_mul, ite_true]
  rw [← ENNReal.ofReal_mul (by unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight; positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (m ^ 2)⁻¹)]
  apply ENNReal.ofReal_le_ofReal
  change referenceUV_steinerWeight κ (Finset.univ.image (fun i => (s / 2) • x (keep i))) *
    ((s / 2) * d) ≤ _
  rw [← hZ]
  calc
    _ ≤ ((1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 * Real.exp (2 * κ * (√(1 / 2 : ℝ) * ℓ))) *
          ((m ^ 2)⁻¹ * Real.exp (2 * m * ℓ)) := mul_le_mul hspatial hd (by dsimp [d]; positivity)
            (by positivity)
    _ = (m ^ 2)⁻¹ * referenceUV_steinerWeight κ X := by
      unfold referenceUV_steinerWeight
      rw [show 2 * κ * ℓ = 2 * κ * (√(1 / 2 : ℝ) * ℓ) + 2 * m * ℓ by dsimp [m]; ring,
        Real.exp_add]
      ring

/-- A signed self-contraction from degree `2*k+2` to the bilinear at the
next shell keeps the spatial exponent. The Gram bound `B*s^k` for `k`
pairs pays the incoming engineering factor, while the half-scale reserve
pays the new first moment (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.32 [`lem:marked-source-comparison`]). -/
theorem continuumSource_selfContraction_variation_le {κ s B : ℝ}
    (hκ : 0 < κ) (hs : 0 < s) (hB : 0 ≤ B) {k : ℕ} (hk : k ≠ 0)
    (μ : VectorMeasure ((Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (keep : Fin 2 ⊕ Fin 1 → Fin (2 * k + 2) ⊕ Fin 1)
    (D : ((Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) → ℂ)
    (hD : μ.Integrable D) (hGram : ∀ x, ‖D x‖ ≤ B * s ^ k) :
    let ν := (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map (fun x => x ∘ keep)
    (∫⁻ y, continuumSourceRemainderWeight κ (s / 2) (k := 0) y
        ∂(centeredSourceMeasure ν 0).variation) ≤
      (ENNReal.ofReal B * ENNReal.ofReal (((κ * (1 - √(1 / 2 : ℝ))) ^ 2)⁻¹)) *
        ∫⁻ x, continuumSourceRemainderWeight κ s (k := k) x ∂μ.variation := by
  intro ν
  let C := ENNReal.ofReal (((κ * (1 - √(1 / 2 : ℝ))) ^ 2)⁻¹)
  let W (x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => s • x i))
  have hW : Measurable W := ((referenceUV_steinerTupleWeight_continuous κ).measurable.comp
    (by fun_prop)).ennreal_ofReal
  have hπ : Measurable (fun x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ => x ∘ keep) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (keep i)
  refine (centeredSourceMeasure_moment_le ν 0 _ (by simp [continuumSourceRemainderWeight])).trans ?_
  refine (referenceUV_projectWeightedVariation_of_bound μ _ hD _ hπ _ (fun x => C * W x)
    (continuumSourceRemainderWeight_measurable κ (s / 2) 0) (measurable_const.mul hW)
    (bilinearWeight_half_le hs hκ keep) (ENNReal.ofReal (B * s ^ k)) ?_).trans_eq ?_
  · intro x
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hGram x)
  · change ENNReal.ofReal (B * s ^ k) * (∫⁻ x, C * W x ∂μ.variation) =
      (ENNReal.ofReal B * C) * ∫⁻ x, continuumSourceRemainderWeight κ s x ∂μ.variation
    have hpoint (x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) :
        continuumSourceRemainderWeight κ s x = ENNReal.ofReal (s ^ k) * W x := by
      simp only [continuumSourceRemainderWeight, hk, ite_false, mul_one, W]
    simp only [hpoint, ENNReal.ofReal_mul hB, lintegral_const_mul _ hW]
    ac_rfl

/-- At the receiving shell the local readout is the signed mass of the
contracted measure before subtraction. The same incoming engineering
weight pays its `k` contraction pairs. -/
theorem continuumSource_selfContraction_readout_le {κ s B : ℝ}
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) {k : ℕ} (hk : k ≠ 0)
    (μ : VectorMeasure ((Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (keep : Fin 2 ⊕ Fin 1 → Fin (2 * k + 2) ⊕ Fin 1)
    (D : ((Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) → ℂ)
    (hD : μ.Integrable D) (hGram : ∀ x, ‖D x‖ ≤ B * s ^ k) :
    let ν := (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map (fun x => x ∘ keep)
    ‖ν Set.univ‖ₑ ≤ ENNReal.ofReal B *
        ∫⁻ x, continuumSourceRemainderWeight κ s (k := k) x ∂μ.variation := by
  classical
  intro ν
  let W (x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => s • x i))
  have hW : Measurable W := ((referenceUV_steinerTupleWeight_continuous κ).measurable.comp
    (by fun_prop)).ennreal_ofReal
  have hW₁ (x) : 1 ≤ W x := by
    let X := Finset.univ.image (fun i => s • x i)
    have hX : X.Nonempty := Finset.univ_nonempty.image _
    have hlen := referenceUV_steinerLength_nonneg X hX
    change 1 ≤ ENNReal.ofReal ((1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 *
      Real.exp (2 * κ * referenceUV_steinerLength X))
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [Metric.diam_nonneg (s := (X : Set (ℝ × ℝ)))]))
      (Real.one_le_exp (by positivity))
  have hπ : Measurable (fun x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ => x ∘ keep) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (keep i)
  refine (ν.enorm_measure_le_variation Set.univ).trans ?_
  rw [← lintegral_one]
  refine (referenceUV_projectWeightedVariation_of_bound μ _ hD _ hπ _ W measurable_const hW
    hW₁ (ENNReal.ofReal (B * s ^ k)) ?_).trans_eq ?_
  · intro x
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hGram x)
  · have hpoint (x : (Fin (2 * k + 2) ⊕ Fin 1) → ℝ × ℝ) :
        continuumSourceRemainderWeight κ s x = ENNReal.ofReal (s ^ k) * W x := by
      simp only [continuumSourceRemainderWeight, hk, ite_false, mul_one, W]
    rw [ENNReal.ofReal_mul hB]
    simp only [hpoint, lintegral_const_mul _ hW, mul_assoc]

/-- The one-pair case uses the original complex covariance, including on
coincident legs, before taking the variation of the result. -/
theorem continuumSource_selfPair_quartic_variation_le {κ s B : ℝ}
    (hκ : 0 < κ) (hs : 0 < s) (hB : 0 ≤ B)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (keep : Fin 2 ⊕ Fin 1 → Fin 4 ⊕ Fin 1)
    (cov : (ℝ × ℝ) → ℂ) (hcov : Measurable cov) (hline : ∀ y, ‖cov y‖ ≤ B * s)
    [IsFiniteMeasure μ.variation] (a b : Fin 4) :
    let ν := (μ.withDensity (fun x => cov (x (.inl a) - x (.inl b)))
      (ContinuousLinearMap.mul ℝ ℂ)).map (fun x => x ∘ keep)
    (∫⁻ y, continuumSourceRemainderWeight κ (s / 2) (k := 0) y
        ∂(centeredSourceMeasure ν 0).variation) ≤
      (ENNReal.ofReal B * ENNReal.ofReal (((κ * (1 - √(1 / 2 : ℝ))) ^ 2)⁻¹)) *
        ∫⁻ x, continuumSourceRemainderWeight κ s (k := 1) x ∂μ.variation :=
  continuumSource_selfContraction_variation_le hκ hs hB (k := 1) Nat.one_ne_zero μ keep _
    (Integrable.of_bound ((hcov.comp (by fun_prop)).aestronglyMeasurable)
      (B * s) (ae_of_all _ fun x => hline _)) (fun x => by simpa using hline _)

/-- The fixed-depth plane limit of a position entry on the absorbed shell. -/
theorem tendsto_positionPropagator_absorbedPlanarShell (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) (w : ℤˣ) (x : ℝ × ℝ) :
    Tendsto (fun L => P.positionPropagator c L j z w x) atTop
      (𝓝 (shellInverseFourierInterpolation (P.shellMultiplier c j z w) x)) := by
  obtain ⟨C, _, hcompare⟩ := P.norm_positionPropagator_sub_planar_le c hc j hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero) :
      Tendsto (fun L : ℝ => C / L ^ 2) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * |x.1|), eventually_ge_atTop (2 * |x.2|)] with L hL h₁ h₂
  exact hcompare L hL w x (by linarith) (by linarith)

/-- The explicit finite-shell Gram mass also bounds the planar absorbed
line. The limit is at fixed depth and ratio, with the actual dressed
multiplier on both sides. -/
theorem norm_absorbedPlanarShell_le (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) (w : ℤˣ) (x : ℝ × ℝ) :
    ‖shellInverseFourierInterpolation (P.shellMultiplier c j z w) x‖ ≤
      (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j := by
  apply le_of_tendsto (tendsto_positionPropagator_absorbedPlanarShell P hc (by linarith) j w x).norm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  obtain ⟨A, D, hAD, hA, hD⟩ := P.positionPropagator_gram_scale c hc hL j hz w
  have hnorm := norm_inner_le_norm (𝕜 := ℂ) (A x) (D 0)
  rw [← hAD, sub_zero] at hnorm
  refine hnorm.trans ?_
  let b := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j
  have hb : 0 ≤ b := by dsimp [b]; positivity [P.sqrtDisc_pos]
  calc
    _ ≤ √b * √b := mul_le_mul (Real.le_sqrt_of_sq_le (hA x))
      (Real.le_sqrt_of_sq_le (hD 0)) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = b := Real.mul_self_sqrt hb

/-- The one-pair estimate for the planar Fourier interpolation of the
actual absorbed shell multiplier. The explicit line constant and ratio
radius are independent of the depth and chirality. -/
theorem continuumSource_selfPair_absorbedShell_variation_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (j : ℕ) (w : ℤˣ) {κ : ℝ} (hκ : 0 < κ)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (keep : Fin 2 ⊕ Fin 1 → Fin 4 ⊕ Fin 1) (a b : Fin 4) :
    let s := ((2 : ℝ) ^ j)⁻¹
    let B := 192 * c / (Real.pi ^ 2 * P.sqrtDisc)
    let G := shellInverseFourierInterpolation (P.shellMultiplier c j z w)
    let ν := (μ.withDensity (fun x => G (x (.inl a) - x (.inl b)))
      (ContinuousLinearMap.mul ℝ ℂ)).map (fun x => x ∘ keep)
    (∫⁻ y, continuumSourceRemainderWeight κ (s / 2) (k := 0) y
        ∂(centeredSourceMeasure ν 0).variation) ≤
      (ENNReal.ofReal B * ENNReal.ofReal (((κ * (1 - √(1 / 2 : ℝ))) ^ 2)⁻¹)) *
        ∫⁻ x, continuumSourceRemainderWeight κ s (k := 1) x ∂μ.variation := by
  intro s B G ν
  have hz' : ‖z‖ < 1 := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity [P.sqrtDisc_pos]
  have hG : Continuous G := P.continuous_planarShell_scale c hc j hz' w
  apply continuumSource_selfPair_quartic_variation_le hκ (show 0 < s by dsimp [s]; positivity)
    hB μ keep G hG.measurable _ a b
  intro y
  simpa [G, B, s, div_eq_mul_inv] using norm_absorbedPlanarShell_le P hc hz j w y

end TiltedIsing.Impl.Reference.Packet7R1
