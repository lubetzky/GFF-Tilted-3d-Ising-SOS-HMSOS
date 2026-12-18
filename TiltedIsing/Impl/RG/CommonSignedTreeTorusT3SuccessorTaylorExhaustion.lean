-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorRegularOrderExhaustion
import all TiltedIsing.Impl.RG.SmoothSourceScalarExtraction
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOrderReadout
import Mathlib.Analysis.Normed.Group.Uniform

/-! # Exhausting the formal order windows at an ordered source readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Grassmann Metric Set
open scoped FirstSourceGaussianBanach Topology

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

private theorem iteratedFDeriv_uniformOn_sourceBall
    {E : Finset CoefficientRgEdge} {J : Type*} {l : Filter J}
    {U : J → CoefficientRgFiniteSource E → ℂ} {V : CoefficientRgFiniteSource E → ℂ}
    {r : ℝ} (hr : 0 < r)
    (hU : ∀ j, AnalyticOnNhd ℂ (U j) (ball 0 r))
    (hV : AnalyticOnNhd ℂ V (ball 0 r))
    (h : TendstoUniformlyOn U V l (ball 0 r)) (m : ℕ)
    (v : Fin m → CoefficientRgFiniteSource E) :
    TendstoUniformlyOn (fun j x => iteratedFDeriv ℂ m (U j) x v)
      (fun x => iteratedFDeriv ℂ m V x v) l (ball 0 (r / 2 ^ m)) := by
  induction m with
  | zero => simpa only [pow_zero, div_one, iteratedFDeriv_zero_apply] using h
  | succ m ih =>
    let s := r / 2 ^ m
    have hs : 0 < s := div_pos hr (by positivity)
    have hSub : ball (0 : CoefficientRgFiniteSource E) s ⊆ ball 0 r :=
      ball_subset_ball (div_le_self hr.le (one_le_pow₀ (by norm_num)))
    let F (j : J) (x : CoefficientRgFiniteSource E) := iteratedFDeriv ℂ m (U j) x (Fin.tail v)
    let f (x : CoefficientRgFiniteSource E) := iteratedFDeriv ℂ m V x (Fin.tail v)
    let eval := ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => CoefficientRgFiniteSource E) ℂ
      (Fin.tail v)
    have hF (j : J) : AnalyticOnNhd ℂ (F j) (ball 0 s) :=
      eval.comp_analyticOnNhd (((hU j).mono hSub).iteratedFDeriv m)
    have hf : AnalyticOnNhd ℂ f (ball 0 s) :=
      eval.comp_analyticOnNhd ((hV.mono hSub).iteratedFDeriv m)
    have hu : TendstoUniformlyOn F f l (ball 0 s) := ih (Fin.tail v)
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    let δ := s / (4 * (1 + ‖v 0‖))
    have hδ : 0 < δ := div_pos hs (by positivity)
    filter_upwards [hu (ε * δ / 2) (by positivity)] with j hj x hx
    have hx' : x ∈ ball (0 : CoefficientRgFiniteSource E) (s / 2) := by
      simpa only [s, pow_succ, div_div] using hx
    have hxS : x ∈ ball (0 : CoefficientRgFiniteSource E) s :=
      ball_subset_ball (half_le_self hs.le) hx'
    rw [dist_eq_norm, ((hV.iteratedFDeriv m) x (hSub hxS)).differentiableAt.iteratedFDeriv_succ_apply_left',
      (((hU j).iteratedFDeriv m) x (hSub hxS)).differentiableAt.iteratedFDeriv_succ_apply_left']
    change ‖fderiv ℂ f x (v 0) - fderiv ℂ (F j) x (v 0)‖ < ε
    rw [← sub_apply, ← fderiv_sub ((hf x hxS).differentiableAt) ((hF j x hxS).differentiableAt)]
    have hb := norm_fderiv_apply_le_of_analyticOn_ball hs (hf.sub (hF j))
      (fun y hy => by simpa only [Pi.sub_apply, ← dist_eq_norm] using (hj y hy).le) hx' (v 0)
    exact hb.trans_lt ((div_lt_iff₀ hδ).2 (by nlinarith [mul_pos hε hδ]))

/-- Ordered source derivatives are continuous under uniform convergence
of analytic scalar evaluations on a common source ball. -/
theorem tendsto_sourceTaylorReadout_of_uniformOn_ball
    {E : Finset CoefficientRgEdge} {J : Type*} {l : Filter J}
    {U : J → CoefficientRgFiniteSource E → ℂ} {V : CoefficientRgFiniteSource E → ℂ}
    {r : ℝ} (hr : 0 < r)
    (hU : ∀ j, AnalyticOnNhd ℂ (U j) (ball 0 r))
    (hV : AnalyticOnNhd ℂ V (ball 0 r))
    (h : TendstoUniformlyOn U V l (ball 0 r)) {m : ℕ} (w : Fin m → E) :
    Tendsto (fun j => coefficientRgSourceTaylorReadout (U j) w) l
      (𝓝 (coefficientRgSourceTaylorReadout V w)) := by
  unfold coefficientRgSourceTaylorReadout
  exact ((iteratedFDeriv_uniformOn_sourceBall hr hU hV h m (fun i => Pi.single (w i) 1)).tendsto_at
    (mem_ball_self (div_pos hr (by positivity)))).const_mul ((m.factorial : ℂ)⁻¹)

private theorem preparedInteraction_analyticAt_of_vacuum
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E) (hZ : AnalyticAt ℂ Z X)
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0) :
    AnalyticAt ℂ (preparedInteraction G A V Z k) X := by
  let Y := moment G A V Z k
  let a := (grassmannScalarPart G.modes).toContinuousLinearMap
  have hY : AnalyticAt ℂ Y X := moment_analyticAt G A V hZ k
  have ha : AnalyticAt ℂ (fun t => (a (Y t))⁻¹) X :=
    ((a.analyticAt _).comp hY).inv hVac
  let lift := (Algebra.linearMap ℂ (Algebra G.modes)).toContinuousLinearMap
  have hNorm : AnalyticAt ℂ (fun t => (a (Y t))⁻¹ • Y t) X := by
    refine (((lift.analyticAt _).comp ha).fun_mul hY).congr (Eventually.of_forall fun t => ?_)
    change algebraMap ℂ (Algebra G.modes) (a (Y t))⁻¹ * Y t = _
    exact (Algebra.smul_def _ _).symm
  have hC : AnalyticAt ℂ (fun t => connected G (Y t)) X :=
    finiteVolumeConnectedInteraction_analyticAt hNorm
  cases k with
  | zero => exact hC
  | succ k =>
    exact ((fieldMap G A V (k+1)).toLinearMap.toContinuousLinearMap.analyticAt _).comp
      (hC.fun_add analyticAt_const)

private theorem scalarUniform_of_normalOrders
    {E : Finset CoefficientRgEdge} {J : Type*} {n : ℕ}
    (f : J → CoefficientRgFiniteSource E → Algebra n)
    (read : Algebra n → ℂ) (hRead : UniformContinuous read) (c : ℂ)
    (u : Finset J → CoefficientRgFiniteSource E → ℂ)
    (v : CoefficientRgFiniteSource E → ℂ) {r : ℝ}
    {B : J → ℝ} (hB : Summable B)
    (hNorm : ∀ j X, X ∈ ball 0 r → ‖f j X‖ ≤ B j)
    (hCut : ∀ F X, u F X = read (∑ j ∈ F, f j X) + c)
    (hLimit : ∀ X ∈ ball 0 r, Tendsto (fun F => u F X) atTop (𝓝 (v X))) :
    TendstoUniformlyOn u v atTop (ball 0 r) := by
  have hU : TendstoUniformlyOn (fun F : Finset J => fun X => read (∑ j ∈ F, f j X))
      (fun X => read (∑' j, f j X)) atTop (ball 0 r) :=
    hRead.comp_tendstoUniformlyOn (tendstoUniformlyOn_tsum hB hNorm)
  have hV (X : CoefficientRgFiniteSource E) (hX : X ∈ ball 0 r) :
      v X = read (∑' j, f j X) + c :=
    tendsto_nhds_unique (hLimit X hX)
      (((hU.tendsto_at hX).add_const c).congr (fun F => (hCut F X).symm))
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  filter_upwards [hU ε hε] with F hF X hX
  rw [hCut, hV X hX, dist_add_right]
  exact hF X hX

/-- On one source disc, a summable envelope on the full regular log
orders gives convergence of all ordered source readouts of its prepared
cutoffs to the original normalized interaction. -/
theorem tendsto_prepareAtShellLogCutoff_readout_of_normalOrders
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) {r : ℝ} (hr : 0 < r)
    (hZ : AnalyticOnNhd ℂ Z (ball 0 r))
    (hEven : ∀ X ∈ ball (0 : CoefficientRgFiniteSource E) r, GrassmannEven (Z X))
    (hVac : ∀ X ∈ ball (0 : CoefficientRgFiniteSource E) r,
      grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0 ∧
      grassmannScalarPart G.modes (moment G A V Z (k+1) X) ≠ 0)
    (B : ℕ → ℝ) (hB : Summable B) {m : ℕ} (w : Fin m → E)
    (I : Finset (Fin (2 * G.modes))) :
    let W := preparedInteraction G A V Z k
    (∀ d X, X ∈ ball 0 r → ‖physicalShellLogOrder G A V k (W X) d‖ ≤ B d) →
    Tendsto (fun F => physicalT3PreparedInteractionReadout
      (prepareAtShellLogCutoff G A V k F W) w I) atTop
      (𝓝 (physicalT3PreparedInteractionReadout (preparedInteraction G A V Z (k+1)) w I)) := by
  intro W hBound
  let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
  let P := G.projection (physicalNativeShellChart A) (k+1)
  let F := ((externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap).toContinuousLinearMap
  let prep := fieldMap G A V (k+1)
  let a := grassmannScalarPart G.modes
  let J := bilinearForm G.modes (kineticSubtraction G A V (k+1))
  let coord := ((monomialBasis G.modes).coord I).toContinuousLinearMap
  let center : Algebra G.modes →ₗ[ℂ] Algebra G.modes := LinearMap.id - a.smulRight 1
  let read := coord.comp (prep.toLinearMap.comp center).toContinuousLinearMap
  let order (d : ℕ) (X : CoefficientRgFiniteSource E) := physicalShellLogOrder G A V k (W X) d
  let target (X : CoefficientRgFiniteSource E) := coord (preparedInteraction G A V Z (k+1) X)
  let window (H : Finset ℕ) (X : CoefficientRgFiniteSource E) :=
    coord (prepareAtShellLogCutoff G A V k H W X)
  have hOrder (d : ℕ) (X : CoefficientRgFiniteSource E) (hX : X ∈ ball 0 r) :
      AnalyticAt ℂ (order d) X :=
    vacuumPlanarSpatial_logOrder_analyticAt F
      (preparedInteraction_analyticAt_of_vacuum G A V Z k X (hZ X hX) (hVac X hX).1) d
  have hCut (H : Finset ℕ) (X : CoefficientRgFiniteSource E) :
      window H X = read (∑ d ∈ H, order (d+1) X) + coord (prep J) := by
    change coord (prep ((∑ d ∈ H, order (d+1) X) - a (∑ d ∈ H, order (d+1) X) • 1 + J)) = _
    rw [map_add, map_add]
    rfl
  have hA (H : Finset ℕ) : AnalyticOnNhd ℂ (window H) (ball 0 r) := by
    intro X hX
    rw [funext (hCut H)]
    exact ((read.analyticAt _).comp (H.analyticAt_fun_sum fun d _ => hOrder (d+1) X hX)).fun_add
      analyticAt_const
  have hTarget : AnalyticOnNhd ℂ target (ball 0 r) := fun X hX =>
    (coord.analyticAt _).comp
      (preparedInteraction_analyticAt_of_vacuum G A V Z (k+1) X (hZ X hX) (hVac X hX).2)
  have hPoint (X : CoefficientRgFiniteSource E) (hX : X ∈ ball 0 r) :
      Tendsto (fun H => window H X) atTop (𝓝 (target X)) :=
    (coord.continuous.tendsto _).comp (tendsto_prepareAtShellLogCutoff_of_summable G A V Z k X
      (hEven X hX) (hVac X hX).1 (hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => hBound d X hX)))
  have hTail := (summable_nat_add_iff 1).2 hB
  have taylorUniformAdd : IsUniformAddGroup (Algebra G.modes) :=
    @SeminormedAddCommGroup.to_isUniformAddGroup _
      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup _ inferInstance)
  have hUniform := scalarUniform_of_normalOrders (fun d X => order (d+1) X)
    read read.uniformContinuous (coord (prep J)) window target hTail
    (fun d X hX => hBound (d+1) X hX) hCut hPoint
  exact tendsto_sourceTaylorReadout_of_uniformOn_ball hr hA hTarget hUniform w

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
