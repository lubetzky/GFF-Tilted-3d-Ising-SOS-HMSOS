-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalMixed
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellMarkedOrder
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAnalyticity
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalTaylor
import Mathlib.Tactic

/-! # Analyticity of a normally convergent sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG Metric Set
open scoped FirstSourceGaussianBanach ENNReal

private theorem normalizedTaylor_hasSum
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {f : X → Y} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ f (ball 0 R))
    (v : X) (hv : ‖v‖ < R / 2) :
    HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹) •
      iteratedFDeriv ℂ m f 0 (fun _ => v)) (f v) := by
  let u : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let U := ball (0 : X) R
  have hu (z : ℂ) : u z = z • v := rfl
  have hop : IsOpen (u ⁻¹' U) := isOpen_ball.preimage u.continuous
  have hzero : u 0 ∈ U := by rw [map_zero]; exact mem_ball_self hR
  have hclosed (z : ℂ) (hz : z ∈ closedBall 0 2) : u z ∈ U := by
    apply mem_ball_zero_iff.mpr
    rw [hu, norm_smul]
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg v)).trans_lt
      (by linarith)
  have hdiff : DifferentiableOn ℂ (f ∘ u) (closedBall 0 2) := fun z hz =>
    ((ha _ (hclosed z hz)).differentiableAt.comp z u.differentiableAt).differentiableWithinAt
  have hpow := hdiff.hasFPowerSeriesOnBall (R := 2) (by norm_num)
  have hone : (1 : ℂ) ∈ eball 0 (2 : ℝ≥0∞) := by norm_num [Metric.mem_eball, edist_dist]
  have hsum := hpow.hasSum_iteratedFDeriv hone
  have hs (m : ℕ) :
      iteratedFDeriv ℂ m (f ∘ u) (0 : ℂ) (fun _ => 1) =
        iteratedFDeriv ℂ m f (0 : X) (fun _ => v) := by
    have hU : IsOpen U := isOpen_ball
    have hSM : ContDiffOn ℂ (m : WithTop ℕ∞) f U := ha.analyticOn.contDiffOn hU.uniqueDiffOn
    have h := u.iteratedFDerivWithin_comp_right hSM hU.uniqueDiffOn hop.uniqueDiffOn hzero le_rfl
    rw [iteratedFDerivWithin_of_isOpen m hop hzero,
      iteratedFDerivWithin_of_isOpen m hU hzero, map_zero] at h
    rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [hu, one_smul]
  simpa only [hs, zero_add, Function.comp_apply, hu, one_smul] using hsum

private theorem sampledShell_pSeriesOnBall_of_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {f : X → Y} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 R)) (hb : ∀ x ∈ closedBall 0 R, ‖f x‖ ≤ C) :
    let p : FormalMultilinearSeries ℂ X Y :=
      fun m => ((m.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ m f 0
    let ρ : ℝ := R / (4 * Real.exp 1)
    HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal ρ) ∧
      ∀ m, ‖p m‖ * ρ ^ m ≤ C * (1 / 4 : ℝ) ^ m := by
  intro p ρ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hbound (m : ℕ) : ‖p m‖ ≤ C * (Real.exp 1 / R) ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [p] using hb 0 (mem_closedBall_self hR.le)
    simpa only [p, norm_smul, norm_inv, Complex.norm_natCast] using
      sampledTerminal_taylorNorm_le hR hC ha hb m hm
  have hmul : (Real.exp 1 / R) * ρ = 1 / 4 := by dsimp only [ρ]; field_simp
  have hmass (m : ℕ) : ‖p m‖ * ρ ^ m ≤ C * (1 / 4 : ℝ) ^ m := calc
    _ ≤ (C * (Real.exp 1 / R) ^ m) * ρ ^ m :=
      mul_le_mul_of_nonneg_right (hbound m) (pow_nonneg hρ.le m)
    _ = _ := by rw [mul_assoc, ← mul_pow, hmul]
  have hg : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnorm : Summable (fun m => ‖p m‖ * ρ ^ m) :=
    (hg.mul_left C).of_nonneg_of_le (fun _ => by positivity) hmass
  have hrad : ENNReal.ofReal ρ ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hρ.le]
    exact p.le_radius_of_summable hnorm
  refine ⟨⟨hrad, ENNReal.ofReal_pos.mpr hρ, fun {v} hv => ?_⟩, hmass⟩
  have hv' : ‖v‖ < ρ := by simpa only [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hv
  have hρR : ρ ≤ R / 2 := by
    dsimp only [ρ]
    have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    exact div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
  have hs := normalizedTaylor_hasSum hR (ha.mono ball_subset_closedBall) v (hv'.trans_le hρR)
  simpa only [p, smul_apply, zero_add] using hs

set_option backward.isDefEq.respectTransparency false in
/-- A summable majorant of the centered connected activity orders on the
actual source disc propagates analyticity across the sampled shell. The
same disc is available at the next step. The local Cauchy radii used in
the proof only depend on the distance to its boundary. This derives the
joint Taylor summability needed in `analyticStep_of_taylorMass` instead
of taking it as a separate input (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.analyticStep_of_orderMajorant
    {d : ℕ} (G : HmsosCanonicalSampledShells d) {E : Finset CoefficientRgEdge}
    (V : CoefficientRgFiniteSource E → Algebra d) (j : ℕ) {R : ℝ} (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ (fun A => G.action (V A) j) (ball 0 R))
    (u : ℕ → ℝ) (hu : Summable u)
    (hb : ∀ r A, A ∈ ball 0 R →
      ‖G.logOrder j (G.action (V A) j) r - G.logOrder j (G.action (V 0) j) r‖ ≤ u r)
    (hzero : Summable fun r => ‖G.logOrder j (G.action (V 0) j) r‖) :
    (∀ A ∈ ball 0 R, Summable fun r => ‖G.logOrder j (G.action (V A) j) r‖) ∧
    AnalyticOnNhd ℂ (fun A => G.shellLog (V A) j - G.shellLog (V 0) j) (ball 0 R) ∧
    AnalyticOnNhd ℂ (fun A => G.action (V A) (j + 1) - G.action (V 0) (j + 1)) (ball 0 R) := by
  let W (A : CoefficientRgFiniteSource E) (r : ℕ) := G.logOrder j (G.action (V A) j) r
  have hs (A : CoefficientRgFiniteSource E) (hA : A ∈ ball 0 R) :
      Summable (fun r => ‖W A r‖) := by
    apply (hu.add hzero).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro r
    have h : ‖W A r‖ ≤ ‖W A r - W 0 r‖ + ‖W 0 r‖ := by
      simpa only [sub_add_cancel] using norm_add_le (W A r - W 0 r) (W 0 r)
    exact h.trans (add_le_add (hb r A hA) le_rfl)
  refine ⟨hs, ?_⟩
  have hloc (A : CoefficientRgFiniteSource E) (hA : A ∈ ball 0 R) :
      AnalyticAt ℂ (fun a => G.shellLog (V (A + a)) j - G.shellLog (V A) j) 0 ∧
      AnalyticAt ℂ (fun a => G.action (V (A + a)) (j + 1) - G.action (V A) (j + 1)) 0 := by
    let r := (R - ‖A‖) / 2
    have hAn := mem_ball_zero_iff.mp hA
    have hr : 0 < r := by dsimp [r]; linarith
    have hp (a : CoefficientRgFiniteSource E) (ha : a ∈ closedBall 0 r) : A + a ∈ ball 0 R := by
      have h := (norm_add_le A a).trans (add_le_add le_rfl (mem_closedBall_zero_iff.mp ha))
      apply mem_ball_zero_iff.mpr (h.trans_lt ?_)
      dsimp [r]
      linarith
    have huu (k : ℕ) : 0 ≤ u k := (norm_nonneg _).trans (hb k 0 (mem_ball_self hR))
    let P (k : ℕ) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) (Algebra d) :=
      fun m => ((m.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ m
        (fun a => W (A + a) k - W A k) 0
    have hrows (k : ℕ) : HasFPowerSeriesOnBall
        (fun a => W (A + a) k - W A k) (P k) 0 (ENNReal.ofReal (r / (4 * Real.exp 1))) ∧
        ∀ m, ‖P k m‖ * (r / (4 * Real.exp 1)) ^ m ≤ (2 * u k) * (1 / 4 : ℝ) ^ m := by
      apply sampledShell_pSeriesOnBall_of_bound hr (mul_nonneg (by norm_num) (huu k))
      · intro a ha
        have hform := G.analyticAt_logOrder j k (hV _ (hp a ha))
        exact (hform.comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const
      · intro a ha
        have h := norm_sub_le (W (A + a) k - W 0 k) (W A k - W 0 k)
        rw [sub_sub_sub_cancel_right] at h
        linarith only [h, hb k (A + a) (hp a ha), hb k A hA]
    have hm : Summable (fun km : ℕ × ℕ => ‖P km.1 km.2‖ * (r / (4 * Real.exp 1)) ^ km.2) := by
      have hg : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((hu.mul_left 2).mul_of_nonneg hg (fun k => mul_nonneg (by norm_num) (huu k))
          (fun _ => by positivity)).of_nonneg_of_le (fun _ => by positivity)
        (fun km => (hrows km.1).2 km.2)
    have hr' : 0 < r / (4 * Real.exp 1) := by positivity
    have h := G.analyticStep_of_taylorMass (fun a => V (A + a)) j hr' P
      (fun k => by simpa only [W, add_zero] using (hrows k).1) hm
      (by simpa only [add_zero] using hs A hA)
    exact ⟨by simpa only [add_zero] using h.2.1 0 (mem_ball_self hr'),
      by simpa only [add_zero] using h.2.2 0 (mem_ball_self hr')⟩
  have uncenter {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      (f : CoefficientRgFiniteSource E → Y)
      (A : CoefficientRgFiniteSource E)
      (hh : AnalyticAt ℂ (fun a => f (A + a) - f A) 0) :
      AnalyticAt ℂ (fun a => f a - f 0) A := by
    let tr (a : CoefficientRgFiniteSource E) := a - A
    have hadd : (fun a => f (A + a) - f A) + (fun _ => f A) = (fun a => f (A + a)) := by
      funext a
      change f (A + a) - f A + f A = f (A + a)
      exact sub_add_cancel _ _
    have h : AnalyticAt ℂ (fun a => f (A + a)) (tr A) := by
      have hu := hh.add (analyticAt_const (v := f A))
      rw [hadd] at hu
      simpa only [tr, sub_self] using hu
    have hsub : AnalyticAt ℂ tr A := analyticAt_id.sub analyticAt_const
    have he : (fun a => f (A + a)) ∘ tr = f := by
      funext a
      change f (A + (a - A)) = f a
      congr 1
      abel
    have hc := h.comp hsub
    rw [he] at hc
    exact hc.sub (analyticAt_const (v := f 0))
  exact ⟨fun A hA => uncenter _ A (hloc A hA).1, fun A hA => uncenter _ A (hloc A hA).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed sampled stop, connected-order majorants give the exact
prefix's absolute shell sums and analyticity of the incoming terminal
interaction on the initial source disc (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The majorants are for the sourced minus zero-source orders of the
physical recursion. -/
theorem HmsosCanonicalSampledShells.analyticPrefix_of_orderMajorants
    {d : ℕ} (G : HmsosCanonicalSampledShells d) {E : Finset CoefficientRgEdge}
    (V : CoefficientRgFiniteSource E → Algebra d) (J : ℕ) {R : ℝ} (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ V (ball 0 R))
    (hmajor : ∀ j < J, ∃ u : ℕ → ℝ, Summable u ∧ ∀ r A, A ∈ ball 0 R →
      ‖G.logOrder j (G.action (V A) j) r - G.logOrder j (G.action (V 0) j) r‖ ≤ u r)
    (hzero : ∀ j < J, Summable fun r => ‖G.logOrder j (G.action (V 0) j) r‖) :
    (∀ A ∈ ball 0 R, ∀ j < J, Summable fun r => ‖G.logOrder j (G.action (V A) j) r‖) ∧
    (∀ j < J, AnalyticOnNhd ℂ (fun A => G.shellLog (V A) j - G.shellLog (V 0) j) (ball 0 R)) ∧
    AnalyticOnNhd ℂ (fun A => G.action (V A) J) (ball 0 R) := by
  choose u hu hb using (fun j : {j // j < J} => hmajor j j.property)
  have hstep (j : ℕ) (hj : j < J)
      (ha : AnalyticOnNhd ℂ (fun A => G.action (V A) j) (ball 0 R)) :=
    G.analyticStep_of_orderMajorant V j hR ha (u ⟨j, hj⟩) (hu ⟨j, hj⟩) (hb ⟨j, hj⟩)
      (hzero j hj)
  have ha (j : ℕ) (hj : j ≤ J) :
      AnalyticOnNhd ℂ (fun A => G.action (V A) j) (ball 0 R) := by
    induction j with
    | zero => simpa only [action] using hV
    | succ j ih =>
      have hj' : j < J := Nat.lt_of_succ_le hj
      have h := (hstep j hj' (ih hj'.le)).2.2
      let f (A : CoefficientRgFiniteSource E) := G.action (V A) (j + 1)
      have he : (fun A => f A - f 0) + (fun _ => f 0) = f := by
        funext A
        change f A - f 0 + f 0 = f A
        exact sub_add_cancel _ _
      have hh : AnalyticOnNhd ℂ ((fun A => f A - f 0) + (fun _ => f 0)) (ball 0 R) :=
        h.add analyticOnNhd_const
      rw [he] at hh
      exact hh
  exact ⟨fun A hA j hj => (hstep j hj (ha j hj.le)).1 A hA,
    fun j hj => (hstep j hj (ha j hj.le)).2.1, ha J le_rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual terminal interaction in the final selected units inherits
analyticity from the sampled prefix. The active discarded-mode projection
and the selected-field change are fixed linear maps on the same frame
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem HmsosCanonicalSampledSourcePrefix.activeTerminal_analytic_of_orderMajorants
    {T : RGTorusShape} {d m n : ℕ} (G : HmsosCanonicalSampledSourcePrefix d m)
    (uv : (RGTorusEdgeOrbit T → ℂ) → ℂ)
    (seed : (RGTorusEdgeOrbit T → ℂ) → Algebra d) (E : Finset CoefficientRgEdge)
    (e : Fin n ↪ Fin m) (t : ℂ) {R : ℝ} (hR : 0 < R)
    (hseed : AnalyticOnNhd ℂ (fun A => seed (torusFirstStepProjectSources T E A)) (ball 0 R))
    (hmajor : ∀ j < G.J, ∃ u : ℕ → ℝ, Summable u ∧ ∀ r A, A ∈ ball 0 R →
      ‖G.shells.logOrder j (G.shells.action (seed (torusFirstStepProjectSources T E A)) j) r -
        G.shells.logOrder j (G.shells.action (seed 0) j) r‖ ≤ u r)
    (hzero : ∀ j < G.J, Summable fun r => ‖G.shells.logOrder j (G.shells.action (seed 0) j) r‖) :
    AnalyticOnNhd ℂ (fun A => ((G.terminalMoments uv seed).selectedUnits t).activeInteraction e
      (torusFirstStepProjectSources T E A)) (ball 0 R) := by
  classical
  let src := torusFirstStepProjectSources T E
  have hsrc : src 0 = 0 := by funext x; simp [src, torusFirstStepProjectSources]
  have h := G.shells.analyticPrefix_of_orderMajorants (seed ∘ src) G.J hR hseed
    (by simpa only [Function.comp_apply, hsrc] using hmajor)
    (by simpa only [Function.comp_apply, hsrc] using hzero)
  let M := (G.terminalMoments uv seed).selectedUnits t
  let r (i : Fin m) (a : Fin n) := if e a = i then (1 : ℂ) else 0
  let Q := (ExteriorAlgebra.map
    (((firstStepGaussianLinearGeneratorMap r r).comp M.integrated).prod M.retained)).toLinearMap
    |>.toContinuousLinearMap
  change AnalyticOnNhd ℂ (fun A => Q (G.shells.action (seed (src A)) G.J)) (ball 0 R)
  exact Q.comp_analyticOnNhd h.2.2

end TiltedIsing.Impl.Transfer

end
