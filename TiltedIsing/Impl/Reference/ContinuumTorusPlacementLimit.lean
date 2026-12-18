-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumTorusEnvelope
public import TiltedIsing.Impl.Reference.ContinuumTorusResidual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Removing the placement window for a signed receiving history -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

private theorem weightedFactor_decay {a s κ t : ℝ} (hs : 0 < s)
    (hκ : 0 ≤ κ) (hk : κ ≤ a / 4) (ht : 0 ≤ t) (hts : t ≤ s) (x : ℝ × ℝ) :
    referenceUV_steinerEdgeWeight κ (t • x) 0 * Real.exp (-a * √(s * ‖x‖)) ≤
      (1 + s * ‖x‖) ^ 2 * Real.exp (-(a / 2) * √(s * ‖x‖)) := by
  have hd : ‖t • x‖ ≤ s * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hts (norm_nonneg _)
  rw [referenceUV_steinerEdgeWeight, dist_zero_right, mul_assoc, ← Real.exp_add]
  gcongr
  calc
    2 * κ * √‖t • x‖ + -a * √(s * ‖x‖) ≤
        2 * κ * √(s * ‖x‖) + -a * √(s * ‖x‖) := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg (s * ‖x‖))]

private theorem integrable_weightedEnvelope {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Integrable (fun x : ℝ × ℝ => (1 + s * ‖x‖) ^ 2 * Real.exp (-(a / 2) * √(s * ‖x‖))) := by
  have h := (referenceUV_planar_weight_integrable (a / 2) (by positivity)).comp_smul hs.ne'
  simpa only [Function.comp_def, norm_smul, Real.norm_eq_abs, abs_of_pos hs] using h

/-- The central representatives of the signed finite receiving history have
an integrable envelope independent of the period. The fixed retained
test may carry the wrap phase. The envelope is on the original signed
kernel before it is integrated or projected (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeReceiving_centralPlacement_dominated
    (D : AdaptedInfraredCutoffData) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (g : ℂ) (j : ℕ), ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
      ∀ (κ t : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
        (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
        (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (_hS : S ∈ wickSpanningTrees)
        (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → ℤˣ)
        {X : Type*} [MeasurableSpace X],
        let I := Fin S.toList.length
        let Y := I → ℝ × ℝ
        ∀ (b w : X × Y → Fin q → ℝ × ℝ),
          (∀ i, Measurable fun x => b x i) → (∀ i, Measurable fun x => w x i) →
          (∀ x i, b x (jetKernelOneStepHistoryBlackEmbedding H i) -
            w x (jetKernelOneStepHistoryWhiteEmbedding H i) = x.2 i) →
          ∀ (T : ℝ → X × Y → ℂ) (Tlimit : X × Y → ℂ) (W : X → ℝ),
            (∀ x, 0 ≤ W x) →
            (∀ L, Measurable (T L)) →
            (∀ L x, ‖T L x‖ ≤ W x.1 *
              ∏ i, referenceUV_steinerEdgeWeight κ (t • x.2 i) 0) →
            (∀ x, Tendsto (fun L => T L x) atTop (𝓝 (Tlimit x))) →
            let B (x : X × Y) (i : Fin q) := (χ i, b x i)
            let E (x : X × Y) (i : Fin q) := (ψ i, w x i)
            let central (L : ℝ) := {x : X × Y | ‖x.2‖ ≤ L / 2}
            let F (L : ℝ) (x : X × Y) := referenceUV_markedDensity A id id e
              (nativeReceivingPlacementCovariance D g j L (B x) (E x)) u S H
            let f (x : X × Y) := referenceUV_markedDensity A id id e
              (absorbedPlanarShellCovariance (packet7C3Parameters D) (packet7InitialRadius D)
                j (nativeStepRatio D g j) (B x) (E x)) u S H
            let Dₗ (L : ℝ) := (central L).indicator (fun x => T L x * F L x)
            ∃ E : Y → ℝ, Integrable E (Measure.pi (fun _ : I => volume)) ∧ (∀ L, Measurable (Dₗ L)) ∧
              (∀ᶠ L in atTop, ∀ x, ‖Dₗ L x‖ ≤ W x.1 * E x.2) ∧
              ∀ x, Tendsto (fun L => Dₗ L x) atTop (𝓝 (Tlimit x * f x)) := by
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  obtain ⟨G, a, hG, ha, hline⟩ := absorbedTorusShell_central_decay P hc
  refine ⟨a / 4, by positivity, ?_⟩
  intro g j hz κ t hκ hk ht hts V _ _ _ q n d A e u S hS H χ ψ X _ I Y
    b w hb hw hor T Tlimit W hW₀ hT hTest hLim B E central F f Dₗ
  let s := ((2 : ℝ) ^ j)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j
  let K := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ * Γ ^ (q - S.toList.length)
  have hK : 0 ≤ K := by dsimp only [K, Γ]; positivity [P.sqrtDisc_pos]
  let envelope (y : ℝ × ℝ) := (1 + s * ‖y‖) ^ 2 * Real.exp (-(a / 2) * √(s * ‖y‖))
  let majorant (y : Y) := (K * (G * s) ^ S.toList.length) * ∏ i : I, envelope (y i)
  have hint : Integrable majorant (Measure.pi (fun _ : I => volume)) :=
    (Integrable.fintype_prod (fun _ : I => integrable_weightedEnvelope ha hs)).const_mul _
  have hcentral (L : ℝ) : MeasurableSet (central L) :=
    measurableSet_le ((continuous_norm.measurable : Measurable (fun y : Y => ‖y‖)).comp
      measurable_snd) measurable_const
  have hMeas (L : ℝ) : Measurable (Dₗ L) := by
    have hC (i k : Fin q) :
        Measurable (fun x : X × Y => nativeReceivingPlacementCovariance D g j L (B x) (E x) i k) := by
      let z := nativeStepRatio D g j
      have hp : Continuous (P.positionPropagator c L j z (χ i)) := by
        unfold positionPropagator
        apply continuous_const.mul
        apply continuous_finsetSum
        intro m _
        exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (momentumPairingCLM (adaptedMode L m)).continuous)))
      simp only [nativeReceivingPlacementCovariance, Matrix.of_apply, B, E]
      split_ifs
      · exact (hp.measurable.comp ((hb i).sub (hw k))).neg
      · exact measurable_const
    let F₀ (M : Fin q → Fin q → ℂ) := referenceUV_markedDensity A id id e (Matrix.of M) u S H
    have hF₀ : Continuous F₀ := referenceUV_markedDensity_continuous A e u Matrix.of
      (fun i k => (continuous_apply k).comp (continuous_apply i)) S hS H
    have hF : Measurable (F L) := hF₀.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval (hC i))
    exact ((hT L).mul hF).indicator (hcentral L)
  have hBound : ∀ᶠ L in atTop, ∀ x, ‖Dₗ L x‖ ≤ W x.1 * majorant x.2 := by
    filter_upwards [eventually_ge_atTop (1 / s)] with L hL
    have hl : 0 < L := (by positivity : 0 < 1 / s).trans_le hL
    have hLs : 1 ≤ s * L := by
      have := (div_le_iff₀ hs).mp hL
      simpa only [mul_comm] using this
    intro x
    dsimp only [Dₗ]
    by_cases hx : x ∈ central L
    · rw [indicator_of_mem hx, norm_mul]
      have hxc (i : I) : ‖x.2 i‖ ≤ L / 2 := (norm_le_pi_norm (x.2) i).trans hx
      let U (i : I) := Real.exp (-a * √(s * ‖x.2 i‖))
      have hnorm : ‖F L x‖ ≤ K * ((G * s) ^ S.toList.length * ∏ i : I, U i) := by
        have hfit := enorm_nativeReceiving_markedDensity_le D g j hl hz A e u S H (B x) (E x)
        have hpre : ‖F L x‖ ≤ ‖contractionCovarianceProduct
            (nativeReceivingPlacementCovariance D g j L (B x) (E x)) H‖ * K := by
          apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
          simpa only [F, K, Γ, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)] using hfit
        refine hpre.trans ?_
        have hpow : (G * s) ^ S.toList.length = ∏ _ : I, G * s := by simp [I]
        rw [mul_comm K, hpow, ← Finset.prod_mul_distrib,
          jetKernelOneStep_history_covariance_prod, norm_prod]
        apply mul_le_mul_of_nonneg_right _ hK
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
        simp only [nativeReceivingPlacementCovariance, Matrix.of_apply, B, E, norm_neg, hor x i]
        split_ifs
        · exact hline j _ hz _ L _ hLs (hxc i)
        · simp only [norm_zero]
          dsimp [U]
          positivity
      refine (mul_le_mul (hTest L x) hnorm (norm_nonneg _) (by
        exact (norm_nonneg _).trans (hTest L x))).trans ?_
      calc
        _ = W x.1 * (K * (G * s) ^ S.toList.length *
            ∏ i : I, referenceUV_steinerEdgeWeight κ (t • x.2 i) 0 * U i) := by
              rw [Finset.prod_mul_distrib]
              ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (hW₀ x.1)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.prod_le_prod₀ (fun _ _ => by unfold referenceUV_steinerEdgeWeight U; positivity)
            (fun i _ => weightedFactor_decay hs hκ hk ht hts (x.2 i))
    · rw [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (hW₀ x.1) (mul_nonneg (mul_nonneg hK (pow_nonneg (mul_nonneg hG.le hs.le) _))
        (Finset.prod_nonneg fun _ _ => by unfold envelope; positivity))
  have hPoint (x : X × Y) : Tendsto (fun L => Dₗ L x) atTop (𝓝 (Tlimit x * f x)) := by
    have hcell : ∀ᶠ L : ℝ in atTop, x ∈ central L := by
      filter_upwards [eventually_ge_atTop (2 * ‖x.2‖)] with L hL
      change ‖x.2‖ ≤ L / 2
      linarith
    refine ((hLim x).mul (tendsto_nativeReceiving_markedPlacement D g j
      (hz.trans_lt (by norm_num)) A e u S hS H (B x) (E x))).congr' ?_
    filter_upwards [hcell] with L hL
    change T L x * F L x = (central L).indicator (fun x => T L x * F L x) x
    exact (indicator_of_mem hL (fun x => T L x * F L x)).symm
  exact ⟨majorant, hint, hMeas, hBound, hPoint⟩

/-- The exact signed finite receiving history in oriented tree coordinates
converges against a moving retained test. The test may grow by one
Steiner weight per selected line and by an integrable weight on the
incoming tuples. The central cell restriction is on those actual
oriented differences; the residual determinant survives the limit
with its signs (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem tendsto_nativeReceiving_centralPlacement_integral
    (D : AdaptedInfraredCutoffData) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (g : ℂ) (j : ℕ), ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
      ∀ (κ t : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∀ {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
        (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
        (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (_hS : S ∈ wickSpanningTrees)
        (H : ContractionHistory q S.toList.length) (χ ψ : Fin q → ℤˣ)
        {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ],
        let I := Fin S.toList.length
        let Y := I → ℝ × ℝ
        let m := μ.prod (Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
        ∀ (b w : X × Y → Fin q → ℝ × ℝ),
          (∀ i, Measurable fun x => b x i) → (∀ i, Measurable fun x => w x i) →
          (∀ x i, b x (jetKernelOneStepHistoryBlackEmbedding H i) -
            w x (jetKernelOneStepHistoryWhiteEmbedding H i) = x.2 i) →
          ∀ (T : ℝ → X × Y → ℂ) (Tlimit : X × Y → ℂ) (W : X → ℝ),
            Integrable W μ → (∀ x, 0 ≤ W x) →
            (∀ L, Measurable (T L)) →
            (∀ L x, ‖T L x‖ ≤ W x.1 *
              ∏ i, referenceUV_steinerEdgeWeight κ (t • x.2 i) 0) →
            (∀ x, Tendsto (fun L => T L x) atTop (𝓝 (Tlimit x))) →
            let B (x : X × Y) (i : Fin q) := (χ i, b x i)
            let E (x : X × Y) (i : Fin q) := (ψ i, w x i)
            let central (L : ℝ) := {x : X × Y | ‖x.2‖ ≤ L / 2}
            let F (L : ℝ) (x : X × Y) := referenceUV_markedDensity A id id e
              (nativeReceivingPlacementCovariance D g j L (B x) (E x)) u S H
            let f (x : X × Y) := referenceUV_markedDensity A id id e
              (absorbedPlanarShellCovariance (packet7C3Parameters D) (packet7InitialRadius D)
                j (nativeStepRatio D g j) (B x) (E x)) u S H
            Tendsto (fun L => ∫ x in central L, T L x * F L x ∂m) atTop
              (𝓝 (∫ x, Tlimit x * f x ∂m)) := by
  obtain ⟨κ₀, hκ₀, h⟩ := nativeReceiving_centralPlacement_dominated D
  refine ⟨κ₀, hκ₀, ?_⟩
  intro g j hz κ t hκ hk ht hts V _ _ _ q n d A e u S hS H χ ψ X _ μ _
    I Y m b w hb hw hor T Tlimit W hW hW₀ hT hTest hLim B E central F f
  obtain ⟨M, hM, hMeas, hBound, hPoint⟩ :=
    h g j hz κ t hκ hk ht hts A e u S hS H χ ψ b w hb hw hor T Tlimit W hW₀ hT hTest hLim
  have hcentral (L : ℝ) : MeasurableSet (central L) :=
    measurableSet_le ((continuous_norm.measurable : Measurable (fun y : Y => ‖y‖)).comp
      measurable_snd) measurable_const
  have he (L : ℝ) : (∫ x in central L, T L x * F L x ∂m) =
      ∫ x, (central L).indicator (fun x => T L x * F L x) x ∂m :=
    (integral_indicator (hcentral L)).symm
  simp only [he]
  exact tendsto_integral_filter_of_dominated_convergence (fun x => W x.1 * M x.2)
    (Eventually.of_forall fun L => (hMeas L).aestronglyMeasurable)
    (hBound.mono fun _ hL => ae_of_all _ hL) (hW.mul_prod hM) (ae_of_all _ hPoint)

end TiltedIsing.Impl.Reference.Packet7R1
