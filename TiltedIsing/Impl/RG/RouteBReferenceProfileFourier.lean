-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferencePoissonSummation
public import TiltedIsing.Impl.RG.RouteBReferencePlaneProfileProduct
public import TiltedIsing.Impl.Reference.PlaneInputPhase
import TiltedIsing.Impl.Reference.PlaneWickTerm
public import TiltedIsing.Impl.Reference.PlaneVectorFubini
import Mathlib.MeasureTheory.Integral.Pi

/-! # Neutral Fourier integration of the ordered source tests -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap InnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 PlaneContract

local notation "P" => ReferenceSamplingPlane
local notation "Spectrum" => SchwartzMap P ℂ
local notation "phase" => fun (p x : P) =>
  Complex.exp (Complex.ofReal (-2 * Real.pi * inner ℝ p x) * Complex.I)

private theorem phase_norm (p x : P) : ‖phase p x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_add_right (p x y : P) : phase p (x + y) = phase p x * phase p y := by
  simp only [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_sum_left {n : ℕ} (p : Fin n → P) (x : P) :
    (∏ i, phase (p i) x) = phase (∑ i, p i) x := by
  simp only [sum_inner, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

/-- With the first source used as the anchor, the translation integral
of the ordered tests leaves one momentum per other source. The anchor's
momentum is the negative sum of the free momenta. -/
theorem packet9RouteB_profileAnchor_integral_eq_neutralFourier
    {n : ℕ} (f : Spectrum) (g : Fin n → Spectrum) (x₀ : P) (x : Fin n → P) :
    (∫ z : P, 𝓕 f (z + x₀) * ∏ i, 𝓕 (g i) (z + x i)) =
      ∫ p : Fin n → P, f (-∑ i, p i) * ∏ i, (phase (p i) (x i - x₀) * g i (p i)) := by
  let F : Spectrum := 𝓕 f
  let d (i : Fin n) := x i - x₀
  let K (z : P) (p : Fin n → P) := F z * ∏ i, (phase (p i) (z + d i) * g i (p i))
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hg : Integrable (fun p : Fin n → P => ∏ i, ‖g i (p i)‖) := by
      rw [volume_pi]
      exact Integrable.fintype_prod fun i => (g i).integrable.norm
    refine (F.integrable.norm.mul_prod hg).mono' (Continuous.aestronglyMeasurable ?_) ?_
    · dsimp [Function.uncurry, K]
      fun_prop
    · exact Filter.Eventually.of_forall fun a => by
        simp only [Function.uncurry, K, norm_mul, Complex.norm_prod, phase_norm, one_mul, le_refl]
  calc
    _ = ∫ z : P, F z * ∏ i, 𝓕 (g i) (z + d i) := by
      let H (z : P) := F z * ∏ i, 𝓕 (g i) (z + d i)
      calc
        _ = ∫ z : P, H (z + x₀) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          change F (z + x₀) * ∏ i, 𝓕 (g i) (z + x i) =
            F (z + x₀) * ∏ i, 𝓕 (g i) ((z + x₀) + d i)
          apply congrArg (F (z + x₀) * ·)
          apply Finset.prod_congr rfl
          intro i _
          rw [show z + x₀ + d i = z + x i by dsimp [d]; abel]
        _ = _ := (measurePreserving_add_right (volume : Measure P) x₀).integral_comp
          (MeasurableEquiv.addRight x₀).measurableEmbedding H
    _ = ∫ z : P, ∫ p : Fin n → P, K z p := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [K, integral_const_mul, SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
      exact congrArg (F z * ·)
        (integral_fintype_prod_volume_eq_prod
          (fun i k => phase k (z + d i) * g i k)).symm
    _ = ∫ p : Fin n → P, ∫ z : P, K z p := integral_integral_swap hK
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have hInv : (∫ z : P, F z * phase (∑ i, p i) z) = f (-∑ i, p i) := by
        have h := congrArg (fun u : Spectrum => u (-∑ i, p i))
          (by simp [F] : (𝓕⁻ F : Spectrum) = f)
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
        simpa only [inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul,
          smul_eq_mul, real_inner_comm, mul_comm] using h
      have hFactor (z : P) :
          K z p = (F z * phase (∑ i, p i) z) *
            ∏ i, (phase (p i) (d i) * g i (p i)) := by
        change F z * ∏ i, (phase (p i) (z + d i) * g i (p i)) = _
        have hp (i : Fin n) :
            phase (p i) (z + d i) * g i (p i) =
              phase (p i) z * (phase (p i) (d i) * g i (p i)) := by
          rw [phase_add_right, mul_assoc]
        simp_rw [hp]
        rw [Finset.prod_mul_distrib, phase_sum_left, mul_assoc]
      simp_rw [hFactor, integral_mul_const, hInv]
      rfl

private theorem physical_eq_planeLatticeEquiv (D : AdaptedInfraredCutoffData) (x : ℝ × ℝ) :
    physical D x = planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) x := by
  apply referencePairCoordinates.injective
  rw [pair_planeLatticeEquiv]
  rfl

private theorem spectralWeight_continuous {n : ℕ} (f : Spectrum) (g : Fin n → Spectrum) :
    Continuous (fun p : Fin n → P => f (-∑ i, p i) * ∏ i, g i (p i)) :=
  (f.continuous.comp ((continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i : Continuous (fun p : Fin n → P => p i))).neg)).mul
    (continuous_finsetProd _ fun i _ => (g i).continuous.comp (continuous_apply i))

private theorem spectralWeight_integrable {n : ℕ} (f : Spectrum) (g : Fin n → Spectrum) :
    Integrable (fun p : Fin n → P => f (-∑ i, p i) * ∏ i, g i (p i)) := by
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have h : Integrable (fun p : Fin n → P => ∏ i, ‖g i (p i)‖) := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun i => (g i).integrable.norm
  refine (h.const_mul C).mono' (spectralWeight_continuous f g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, Complex.norm_prod]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The scalar plane row paired with the ordered source profiles is the
neutral spectral integral of its retained-momentum readout. This uses the
same physical position map as the tested rows. -/
theorem packet9RouteB_planeProfilePairing_eq_neutralFourier
    (D : AdaptedInfraredCutoffData) {n : ℕ} (J : Fin (n+1) → Spectrum)
    (ν : VM 0 (n+1)) [IsFiniteMeasure ν.variation] :
    let S (i : Fin (n+1)) := (𝓕⁻ (J i) : Spectrum)
    let η (p : Fin n → P) := Fin.cons (-∑ i, p i) p
    let κ (p : Fin n → P) := Sum.elim (Fin.elim0 : Fin 0 → P) (η p)
    (∫ᵛ x, (∫ z : P, ∏ i, J i (z + physical D (x (.inr i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      ∫ p : Fin n → P, (∏ i, S i (η p i)) *
        ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) (κ p) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  intro S η κ
  let T := planeRetainedTest (t := 0) (m := n+1) (packet7C3Parameters D) (planeHalf_pos D)
  let W (p : Fin n → P) := ∏ i, S i (η p i)
  have hT (x : Pos 0 (n+1)) (p : Fin n → P) :
      T (κ p) x =
        ∏ i : Fin n, phase (p i) (physical D (x (.inr i.succ)) - physical D (x (.inr 0))) := by
    have hZero : ∑ i, κ p i = 0 := by
      simp [κ, η, Fintype.sum_sum_type, Fin.sum_univ_succ]
    dsimp only [T]
    rw [← planeRetainedTest_reanchor _ _ _ hZero (.inr 0) x]
    simp only [planeRetainedTest, Fintype.prod_sum_type, Fin.prod_univ_zero, one_mul,
      Fin.prod_univ_succ, κ, Sum.elim_inr, η, Fin.cons_zero, Fin.cons_succ, referenceUV_reanchor,
      sub_self, map_zero, planeLinePairing_apply, inner_zero_right, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    apply Finset.prod_congr rfl
    intro i _
    rw [← physical_eq_planeLatticeEquiv D, map_sub]
  have hPoint (x : Pos 0 (n+1)) :
      (∫ z : P, ∏ i, J i (z + physical D (x (.inr i)))) = ∫ p, W p * T (κ p) x := by
    have hJ (i : Fin (n+1)) (z : P) : J i z = 𝓕 (S i) z := by
      change J i z = (𝓕 (S i) : Spectrum) z
      simp [S]
    simp_rw [hJ]
    simp only [Fin.prod_univ_succ]
    rw [packet9RouteB_profileAnchor_integral_eq_neutralFourier]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hT, show W p = S 0 (-∑ i, p i) * ∏ i : Fin n, S i.succ (p i) by
      simp only [W, η, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ],
      Finset.prod_mul_distrib]
    dsimp only
    ring
  have hW_eq : W = fun p => S 0 (-∑ i, p i) * ∏ i : Fin n, S i.succ (p i) := by
    funext p
    simp only [W, η, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hW : Integrable W := by
    rw [hW_eq]
    exact spectralWeight_integrable (S 0) (S ∘ Fin.succ)
  have hContinuous : Continuous (fun a : Pos 0 (n+1) × (Fin n → P) => W a.2 * T (κ a.2) a.1) := by
    simp_rw [hT, hW_eq]
    exact (spectralWeight_continuous (S 0) (S ∘ Fin.succ) |>.comp continuous_snd).mul
      (continuous_finsetProd _ fun i _ => by fun_prop)
  have hInt : Integrable (fun a : Pos 0 (n+1) × (Fin n → P) => W a.2 * T (κ a.2) a.1)
      (ν.variation.prod volume) := by
    refine ((integrable_const (μ := ν.variation) (1 : ℝ)).mul_prod hW.norm).mono'
      hContinuous.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
    simp only [norm_mul, T, norm_planeRetainedTest, mul_one, one_mul, le_refl]
  calc
    _ = ∫ᵛ x, (∫ p, W p * T (κ p) x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
      VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall hPoint)
    _ = ∫ p, (∫ᵛ x, W p * T (κ p) x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :=
      vectorIntegral_integral_comm ν volume _ hContinuous.measurable hInt
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      change (∫ᵛ x, W p * T (κ p) x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
        W p * ∫ᵛ x, T (κ p) x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]
      have hM : Measurable (T (κ p)) := measurable_planeRetainedTest _ (planeHalf_pos D) (κ p)
      have hI : ν.Integrable (T (κ p)) :=
        (integrable_const (μ := ν.variation) (1 : ℝ)).mono' hM.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => (norm_planeRetainedTest _ _ _ x).le)
      exact vectorIntegral_const_mul ν (W p) _ hM hI

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
