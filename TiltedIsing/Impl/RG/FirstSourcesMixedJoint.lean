-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesProductTaylor
public import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic

/-! # Joint analyticity with pure sources retained

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The positive Taylor envelope has one factor
`exp(r*norm(l))-1` per pure vertex, rather than discarding its smallness.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology ENNReal NNReal
namespace TiltedIsing.Impl.RG

/-- Joint mixed source summand, before any signed resummation. -/
noncomputable def firstSourceMixedJointTerm {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ι → ℕ) (l : (i : ι) → Fin (m i) → E →L[ℂ] ℂ)
    (pure : (i : ι) → Fin (m i) → Bool) (X : ι → ℂ) (i : ι) (y : E) : ℂ :=
  X i * ∏ v, if pure i v then Complex.exp (l i v y)-1 else Complex.exp (l i v y)

/-- A summable positive exponential envelope proves genuine joint
analyticity of the mixed source series on the same ball. This is an
internal analytic lemma; the actual envelope is supplied by the
canonical mixed cumulant convergence theorem.
-/
theorem firstSourceMixedJoint_analytic_of_envelope {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ι → ℕ) (l : (i : ι) → Fin (m i) → E →L[ℂ] ℂ)
    (pure : (i : ι) → Fin (m i) → Bool) (X : ι → ℂ)
    (r : ℝ≥0) (hr : 0 < r)
    (hs : Summable (fun i => ‖X i‖ * ∏ v,
      if pure i v then Real.exp ((r : ℝ)*‖l i v‖)-1 else Real.exp ((r : ℝ)*‖l i v‖))) :
    AnalyticOnNhd ℂ (fun y => ∑' i, firstSourceMixedJointTerm m l pure X i y)
      (Metric.ball 0 r) := by
  let A := Σ i : ι, Fin (m i) → ℕ
  let degree := fun a : A => ∑ v, a.2 v
  let p := fun a : A => firstSourceProductTaylorMap (l a.1) (pure a.1) (X a.1) a.2
  let H := fun a : A => ‖X a.1‖ * ∏ v,
    firstSource_expMajorant (pure a.1 v) ((r : ℝ)*‖l a.1 v‖) (a.2 v)
  have hH (a : A) : 0 ≤ H a := by
    dsimp [H]
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun v _ =>
      firstSource_expMajorant_nonneg _ (by positivity) _))
  have hHs (i : ι) : HasSum (fun n : Fin (m i) → ℕ => H ⟨i,n⟩)
      (‖X i‖ * ∏ v,
        if pure i v then Real.exp ((r : ℝ)*‖l i v‖)-1 else Real.exp ((r : ℝ)*‖l i v‖)) := by
    exact (firstSource_fin_product_hasSum (m i)
      (fun v => firstSource_expMajorant (pure i v) ((r : ℝ)*‖l i v‖)) _
      (fun v => firstSource_expMajorant_norm_summable _ _ (by positivity))
      (fun v => firstSource_expMajorant_hasSum _ _)).2.mul_left ‖X i‖
  have hHsum : Summable H := by
    apply (summable_sigma_of_nonneg hH).mpr
    exact ⟨fun i => (hHs i).summable,by simpa only [(hHs _).tsum_eq] using hs⟩
  have hps : Summable (fun a : A => ‖p a‖*(r : ℝ)^(degree a)) := by
    apply hHsum.of_nonneg_of_le (fun _ => by positivity)
    intro a
    exact firstSourceProductTaylorMap_norm_le _ _ _ _ _ r.property
  have hf := firstSourceHomogeneous_hasFPowerSeriesOnBall_tsum degree p r hr hps
  have hident : Set.EqOn (fun y => ∑' a : A, p a (fun _ => y))
      (fun y => ∑' i, firstSourceMixedJointTerm m l pure X i y)
      (Metric.eball (0 : E) r) := by
    intro y hy
    have hyr : ‖y‖ ≤ (r : ℝ) := by
      have he : (‖y‖₊ : ℝ≥0∞) < r := by
        simpa only [Metric.mem_eball,edist_zero_right,enorm] using hy
      exact_mod_cast he.le
    have heval : Summable (fun a : A => ‖p a (fun _ => y)‖) := by
      apply hps.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro a
      calc
        _ ≤ ‖p a‖ * ∏ _v : Fin (degree a), ‖y‖ := (p a).le_opNorm _
        _ = ‖p a‖ * ‖y‖^(degree a) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyr _) (norm_nonneg _)
    change (∑' a : A, p a (fun _ => y)) = ∑' i, firstSourceMixedJointTerm m l pure X i y
    rw [heval.of_norm.tsum_sigma]
    apply tsum_congr
    intro i
    exact (firstSourceProductTaylorMap_hasSum (l i) (pure i) (X i) y).tsum_eq
  have hf' := (hf.congr hident).analyticOnNhd
  intro y hy
  apply hf' y
  rw [Metric.eball_coe]
  exact hy

end TiltedIsing.Impl.RG
