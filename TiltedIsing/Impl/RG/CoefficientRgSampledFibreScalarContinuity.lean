-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedScalarContinuity
import Mathlib.Tactic

/-! # The common scalar radius for fixed-weight sampled charts -/

public section

namespace TiltedIsing.Impl.RG

/-- Uniform determinant and kinetic reserves give a single scalar activity
radius across the fibres. Continuity of the chart and of the histories
is only used inside each fibre (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledCanonicalNormalization_continuous_fibres_of_chartBounds
    {I : Type*} {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
    (D : ∀ i, Y i → AdaptedInfraredCutoffData) (i₀ : I) (y₀ : Y i₀)
    (hScale : ∀ i y, (D i y).shell.dStar = (D i₀ y₀).shell.dStar)
    (hProfile : ∀ i y, (D i y).shell.chi = (D i₀ y₀).shell.chi)
    (hA : ∀ i, Continuous fun y => (D i y).A.toContinuousLinearMap)
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hL : ∀ i y, m ≤ ‖linearDispersion (D i y).shell 0 (jetMomentumBasis 0)‖)
    (hDet : ∀ i y, d ≤ |LinearMap.det (D i y).A.toLinearEquiv.toLinearMap|)
    (hShell : ∀ i y (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D i y) k C.κ C.c₁ C.cΓ (criticalComplexShells (D i y) z true k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : I) {X : Type*} [TopologicalSpace X],
      ∀ (f : X → Y i), Continuous f →
      ∀ (l : X → ℕ → ℝ), (∀ k, Continuous fun x => l x k) → (∀ x k, |l x k| ≤ r) →
      let R x := criticalCausalNormalization (criticalCanonicalNormalizationJet (D i (f x)) (l x))
      (∀ j, Continuous fun x => (R x).z j) ∧ ∀ j, Continuous fun x => (R x).Z j := by
  let B := Metric.closedBall (0 : ℝ) 1
  let Z := Σ i, Y i × (ℕ → B)
  let D' (z : Z) := D z.1 z.2.1
  let z₀ : Z := ⟨i₀, y₀, fun _ => ⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let D₀ := |LinearMap.det (D i₀ y₀).A.toLinearEquiv.toLinearMap|
  have hD₀ : 0 < D₀ := hd.trans_le (hDet i₀ y₀)
  have hΔ : Continuous fun z : Z => |LinearMap.det (D' z).A.toLinearEquiv.toLinearMap| / D₀ :=
    continuous_sigma fun i =>
      (((ContinuousLinearMap.continuous_det.comp (hA i)).abs.comp continuous_fst).div_const D₀)
  obtain ⟨r, hr, hScalar⟩ := coefficientRgSampledCanonicalNormalization_continuous_of_chart
    D' z₀ (fun z => hScale z.1 z.2.1) (fun z => hProfile z.1 z.2.1) C hC
    (div_pos hd hD₀) hm (fun z => hL z.1 z.2.1) (fun z => hShell z.1 z.2.1) hΔ
    (fun z => div_le_div_of_nonneg_right (hDet z.1 z.2.1) hD₀.le)
  let l₀ (z : Z) (k : ℕ) : ℝ := r * (z.2.2 k).val
  have hl₀ (k : ℕ) : Continuous fun z : Z => l₀ z k :=
    continuous_sigma fun _ => (continuous_subtype_val.comp ((continuous_apply k).comp
      continuous_snd)).const_mul r
  have hSmall (z : Z) (k : ℕ) : |l₀ z k| ≤ r := by
    have hk : |(z.2.2 k).val| ≤ 1 := by
      have h := (z.2.2 k).property
      change dist (z.2.2 k).val 0 ≤ 1 at h
      rwa [Real.dist_eq, sub_zero] at h
    simpa only [l₀, abs_mul, abs_of_pos hr, mul_one] using
      mul_le_mul_of_nonneg_left hk hr.le
  obtain ⟨hz, hZ⟩ := hScalar l₀ hl₀ hSmall
  refine ⟨r, hr, ?_⟩
  intro i X _ f hf l hl hSmall' R
  let b (x : X) (k : ℕ) : B := ⟨l x k / r, by
    simpa [B, Metric.mem_closedBall, Real.dist_eq, abs_div, abs_of_pos hr,
      div_le_iff₀ hr] using hSmall' x k⟩
  let F (x : X) : Z := ⟨i, f x, b x⟩
  have hF : Continuous F := continuous_sigmaMk.comp (hf.prodMk (continuous_pi fun k =>
    continuous_induced_rng.mpr ((hl k).div_const r)))
  have heq (x : X) : l₀ (F x) = l x := by
    funext k
    change r * (l x k / r) = l x k
    rw [mul_comm]
    exact div_mul_cancel₀ _ hr.ne'
  refine ⟨fun j => ((hz j).comp hF).congr (fun x => ?_),
    fun j => ((hZ j).comp hF).congr (fun x => ?_)⟩
  · change (criticalCausalNormalization (criticalCanonicalNormalizationJet
      (D i (f x)) (l₀ (F x)))).z j = _
    rw [heq x]
  · change (criticalCausalNormalization (criticalCanonicalNormalizationJet
      (D i (f x)) (l₀ (F x)))).Z j = _
    rw [heq x]

end TiltedIsing.Impl.RG
