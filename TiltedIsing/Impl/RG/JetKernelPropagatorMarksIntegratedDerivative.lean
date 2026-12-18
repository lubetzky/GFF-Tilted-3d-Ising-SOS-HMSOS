-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDegreeReserve
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksBBF
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCofactors
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Integrated BBF marks

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Differentiation of an absolutely
dominated BBF integral gives the signed sum of marked lines and
marked determinant entries. An empty residual determinant retains
only the line marks.
-/

public section
open Classical MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG

/-- Integrate the exact signed BBF derivative. The derivative envelope
is uniform on the interval of perturbation parameters. -/
theorem jetBBFIntegral_hasDerivAt_of_dominated
    {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset I) (r : ℕ) (f df : ℝ → X → I → ℂ)
    (M dM : ℝ → X → Matrix (Fin (r+1)) (Fin (r+1)) ℂ)
    (a : X → ℂ) (θ : ℝ) (U : Set ℝ) (hU : U ∈ 𝓝 θ)
    (b : X → ℝ) (hb : Integrable b μ)
    (hf : ∀ᵐ x ∂μ, ∀ t ∈ U, ∀ i ∈ s, HasDerivAt (fun z => f z x i) (df t x i) t)
    (hM : ∀ᵐ x ∂μ, ∀ t ∈ U, ∀ i j, HasDerivAt (fun z => M z x i j) (dM t x i j) t) :
    let F (t : ℝ) (x : X) := a x * ((∏ e ∈ s, f t x e) * (M t x).det)
    let dF (t : ℝ) (x : X) := a x * (
      (∑ e ∈ s, ((∏ j ∈ s.erase e, f t x j) * df t x e) * (M t x).det) +
      ∑ j, ∑ i, (∏ e ∈ s, f t x e) * jetGramEntryMark (M t x) (dM t x) i j)
    (∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (F t) μ) →
    Integrable (F θ) μ → AEStronglyMeasurable (dF θ) μ →
    (∀ᵐ x ∂μ, ∀ t ∈ U, ‖dF t x‖ ≤ b x) →
    Integrable (dF θ) μ ∧ HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, dF θ x ∂μ) θ := by
  dsimp only
  intro hmeas hvalue hmark hbound
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hmeas hvalue hmark hbound hb
  filter_upwards [hf, hM] with x hx hmx
  intro t ht
  exact
    (jetBBFIntegrand_hasDerivAt s (fun i z => f z x i) (df t x) (fun z => M z x) (dM t x)
      t (hx t ht) (hmx t ht)).const_mul (a x)

/-- The positive degree-reserve bound when there is no leftover
determinant. Every mark is on a tree line. -/
theorem jetBBFLineMarks_degreeReserve_le
    {l : ℕ} (g dg : Fin l → ℂ) (w : Fin l → ℝ)
    (d : ℝ) (hd : 0 ≤ d)
    (hg : ∀ i, ‖g i‖ ≤ w i) (hdg : ∀ i, ‖dg i‖ ≤ d * w i) {N : ℕ} (hN : l ≤ N) :
    (4 / 5 : ℝ)^N * ∑ e : Fin l, ‖(∏ j ∈ Finset.univ.erase e, g j) * dg e‖ ≤
      250 * d * ∏ e, w e := by
  have hw i : 0 ≤ w i := (norm_nonneg _).trans (hg i)
  let W := ∏ e, w e
  have hW : 0 ≤ W := Finset.prod_nonneg fun i _ => hw i
  have he (e : Fin l) : ‖(∏ j ∈ Finset.univ.erase e, g j) * dg e‖ ≤ d * W := by
    rw [norm_mul, norm_prod]
    calc
      _ ≤ (∏ j ∈ Finset.univ.erase e, w j) * (d * w e) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hg j))
          (hdg e) (norm_nonneg _) (Finset.prod_nonneg fun j _ => hw j)
      _ = d * W := by
        rw [show W = w e * ∏ j ∈ Finset.univ.erase e, w j from
          (Finset.mul_prod_erase _ _ (Finset.mem_univ e)).symm]
        ring
  have hline : (∑ e : Fin l, ‖(∏ j ∈ Finset.univ.erase e, g j) * dg e‖) ≤ l * (d * W) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  have hres : (l : ℝ) * (4 / 5 : ℝ)^N ≤ 250 := by
    simpa using jetPropagatorMark_degreeReserve N l 0 (by simpa using hN)
  calc
    _ ≤ (4 / 5 : ℝ)^N * (l * (d * W)) := mul_le_mul_of_nonneg_left hline (by positivity)
    _ = ((l : ℝ) * (4 / 5 : ℝ)^N) * (d * W) := by ring
    _ ≤ 250 * (d * W) := mul_le_mul_of_nonneg_right hres (mul_nonneg hd hW)
    _ = _ := by dsimp only [W]; ring

end TiltedIsing.Impl.RG
