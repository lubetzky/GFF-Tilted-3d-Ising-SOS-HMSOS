-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceJointAnalytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-! # Joint differentiation of a bounded physical lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter Asymptotics Set
open scoped Topology

private theorem physicalLine_deriv_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) {R M : ℝ} (hR : 0 < R) (hM : ∀ x ∈ ball (0 : E) R, ‖f x‖ ≤ M)
    (hL : ∀ (x v : E) (t : ℂ), x + t • v ∈ ball (0 : E) R →
      AnalyticAt ℂ (fun u : ℂ => f (x + u • v)) t)
    (d : E → F) (hd : ∀ v, HasDerivAt (fun t : ℂ => f (t • v)) (d v) 0)
    (v w : E) : d (v+w) = d v + d w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro φ
  let P : (Fin 2 → ℂ) →L[ℂ] E :=
    ((ContinuousLinearMap.proj (0 : Fin 2)).smulRight v) +
      ((ContinuousLinearMap.proj (1 : Fin 2)).smulRight w)
  let g (u : Fin 2 → ℂ) := φ (f (P u))
  let r := R / (‖P‖ + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  have hball (u : Fin 2 → ℂ) (hu : u ∈ ball 0 r) : P u ∈ ball (0 : E) R := by
    rw [mem_ball_zero_iff] at hu ⊢
    refine (P.le_opNorm u).trans_lt ?_
    calc
      _ ≤ (‖P‖ + 1) * ‖u‖ := by gcongr; linarith
      _ < (‖P‖ + 1) * r := mul_lt_mul_of_pos_left hu (by positivity)
      _ = R := by dsimp [r]; field_simp
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  have ha : AnalyticAt ℂ g 0 := by
    apply coefficientRg_analyticAt_zero_of_analytic_lines g hr
      (mul_nonneg (norm_nonneg φ) hM₀)
    · exact fun u hu => (φ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM (P u) (hball u hu)) (norm_nonneg _))
    · intro u b t ht
      have hp : P u + t • P b ∈ ball (0 : E) R := by
        simpa only [map_add, map_smul] using hball _ ht
      have h := hL (P u) (P b) t hp
      simpa only [g, Function.comp_def, map_add, map_smul] using (φ.analyticAt _).comp h
  let L := fderiv ℂ g 0
  have hRead (a : Fin 2 → ℂ) : L a = φ (d (P a)) := by
    have hab : HasDerivAt (fun t : ℂ => t • a) a 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const a
    have hg : HasFDerivAt g L ((0 : ℂ) • a) := by
      rw [zero_smul]
      exact ha.differentiableAt.hasFDerivAt
    have h₁ := hg.comp_hasDerivAt 0 hab
    have h₂ := φ.hasFDerivAt.comp_hasDerivAt 0 (hd (P a))
    exact h₁.unique (by simpa only [g, Function.comp_def, map_smul] using h₂)
  let e₀ : Fin 2 → ℂ := Pi.single 0 1
  let e₁ : Fin 2 → ℂ := Pi.single 1 1
  have he₀ : P e₀ = v := by simp [P,e₀]
  have he₁ : P e₁ = w := by simp [P,e₁]
  have h := map_add L e₀ e₁
  rw [hRead, hRead, hRead, map_add P, he₀, he₁] at h
  simpa only [map_add] using h

/-- Recover a joint Fréchet derivative from holomorphic line restrictions
of the same bounded Banach-valued function. The quadratic error estimate is
uniform over the unit directions, so the output is a Fréchet derivative. -/
theorem item4Physical_hasFDerivAt_zero_of_boundedAnalyticLines
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ x ∈ ball (0 : E) R, ‖f x‖ ≤ M)
    (hLine : ∀ (x v : E) (t : ℂ), x + t • v ∈ ball (0 : E) R →
      AnalyticAt ℂ (fun u : ℂ => f (x + u • v)) t) :
    ∃ d : E →L[ℂ] F, HasFDerivAt f d 0 ∧
      (∀ v : E, HasDerivAt (fun t : ℂ => f (t • v)) (d v) 0) ∧
      ‖d‖ ≤ 2 * M / R
    := by
  let g (v : E) (t : ℂ) := f (t • v)
  let d (v : E) := deriv (g v) 0
  have hG (v : E) (t : ℂ) (ht : t • v ∈ ball (0 : E) R) : AnalyticAt ℂ (g v) t := by
    simpa only [g,zero_add] using hLine 0 v t (by simpa using ht)
  have hd (v : E) : HasDerivAt (g v) (d v) 0 :=
    (hG v 0 (by simpa using mem_ball_self (x := (0 : E)) hR)).differentiableAt.hasDerivAt
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  have hBall {v : E} (hv : 0 < ‖v‖) {t : ℂ} (ht : t ∈ ball 0 (R / ‖v‖)) :
      t • v ∈ ball (0 : E) R := by
    rw [mem_ball_zero_iff,norm_smul]
    exact (lt_div_iff₀ hv).mp (mem_ball_zero_iff.mp ht)
  have hBound (v : E) : ‖d v‖ ≤ (2 * M / R) * ‖v‖ := by
    by_cases hv : v = 0
    · subst v
      simp [d,g]
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hm : MapsTo (g v) (ball 0 (R / ‖v‖)) (closedBall (g v 0) (2*M)) := by
      intro t ht
      rw [mem_closedBall,dist_eq_norm]
      have hp := hM (t • v) (hBall hv' ht)
      have h₀ := hM 0 (mem_ball_self hR)
      dsimp only [g]
      rw [zero_smul]
      linarith only [norm_sub_le (f (t • v)) (f 0),hp,h₀]
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball
      (fun t ht => (hG v t (hBall hv' ht)).differentiableAt.differentiableWithinAt) hm
      (div_pos hR hv')
    calc
      ‖d v‖ ≤ 2*M/(R/‖v‖) := h
      _ = (2*M/R)*‖v‖ := by rw [div_div_eq_mul_div,mul_div_right_comm]
  have hsmul (c : ℂ) (v : E) : d (c • v) = c • d v := by
    have hh : HasDerivAt (fun t : ℂ => t * c) c 0 := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id (0 : ℂ)).mul_const c
    have hp : HasDerivAt (g v) (d v) (0 * c) := by simpa using hd v
    have he := hp.scomp 0 hh
    exact (hd (c • v)).unique (by simpa only [Function.comp_def,g,smul_smul] using he)
  let l : E →ₗ[ℂ] F :=
    ⟨⟨d,physicalLine_deriv_add f hR hM hLine d hd⟩, hsmul⟩
  let L := l.mkContinuous (2*M/R) hBound
  refine ⟨L,?_,hd,l.mkContinuous_norm_le (by positivity) hBound⟩
  apply HasFDerivAt.of_isLittleO
  have hPow : (fun x : E => ‖x‖ ^ (2 : ℕ)) =o[𝓝 (0 : E)] fun x => ‖x - 0‖ := by
    simpa only [sub_zero,Function.comp_def] using
      (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto tendsto_norm_zero
  refine IsBigO.trans_isLittleO (g := fun x : E => ‖x‖ ^ (2 : ℕ)) ?_ (isLittleO_norm_right.mp hPow)
  apply IsBigO.of_bound (4 * M / R^2)
  filter_upwards [ball_mem_nhds (0 : E) hR] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ‖f x - f 0 - d (x - 0)‖ ≤ 4*M/R^2*‖x‖^2
  rw [sub_zero]
  by_cases hx₀ : x = 0
  · subst x
    simp [d,g]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  let r := R / ‖x‖
  let a (t : ℂ) := g x t - f 0 - t • d x
  have ha₀ : a 0 = 0 := by simp [a,g]
  have ha : DifferentiableOn ℂ a (ball 0 r) := fun t ht =>
    (((hG x t (hBall hx' ht)).differentiableAt.sub_const _).sub
      (differentiableAt_id.smul_const _)).differentiableWithinAt
  have ha' : HasDerivAt a 0 0 := by
    have ht : HasDerivAt (fun t : ℂ => t • d x) (d x) 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const (d x)
    simpa only [a,sub_self] using ((hd x).sub_const (f 0)).fun_sub ht
  have ho : (fun t => a t - a 0) =o[𝓝 (0 : ℂ)] fun t => ‖t - 0‖ ^ (1 : ℕ) := by
    simpa only [pow_one,sub_zero,smul_zero] using
      (isLittleO_norm_right.mpr ha'.isLittleO)
  have haB : MapsTo a (ball 0 r) (closedBall (a 0) (4*M)) := by
    intro t ht
    rw [mem_closedBall,ha₀,dist_zero_right]
    have hb := hM (t • x) (hBall hx' ht)
    have ht' : ‖t‖ ≤ r := (mem_ball_zero_iff.mp ht).le
    have hp : ‖t • d x‖ ≤ 2*M := by
      rw [norm_smul]
      calc
        _ ≤ r * ((2*M/R) * ‖x‖) :=
          mul_le_mul ht' (hBound x) (norm_nonneg _) (div_nonneg hR.le hx'.le)
        _ = _ := by dsimp only [r]; field_simp
    change ‖g x t - f 0 - t • d x‖ ≤ 4*M
    linarith only [norm_sub_le (g x t - f 0) (t • d x),norm_sub_le (g x t) (f 0),
      show ‖g x t‖ ≤ M from hb,hM 0 (mem_ball_self hR),hp]
  have h₁ : (1 : ℂ) ∈ ball 0 r := by
    rw [mem_ball_zero_iff,norm_one,lt_div_iff₀ hx',one_mul]
    exact mem_ball_zero_iff.mp hx
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO ha haB ho h₁
  rw [ha₀,dist_zero_right,dist_zero_right,norm_one] at he
  calc
    _ = ‖a 1‖ := by simp [a,g]
    _ ≤ 4*M*(1/r)^2 := he
    _ = _ := by dsimp only [r]; rw [div_div_eq_mul_div,one_mul,div_pow]; ring

/-- Local bounds and complex directional derivatives at every point of
an open domain give a Fréchet derivative at each point. This uses all
affine line restrictions through each neighborhood, including shifted ones. -/
theorem item4Physical_hasFDerivAt_of_boundedDirections_on_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (U : Set E) (hU : IsOpen U) {M : ℝ} (hM : ∀ x ∈ U, ‖f x‖ ≤ M)
    (hDir : ∀ x ∈ U, ∀ v : E,
      ∃ d : F, HasDerivAt (fun t : ℂ => f (x + t • v)) d 0) :
    ∀ x ∈ U, HasFDerivAt f (fderiv ℂ f x) x := by
  intro x hx
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hU x hx
  let g (z : E) := f (x + z)
  have hSub {z : E} (hz : z ∈ ball (0 : E) r) : x + z ∈ U := by
    apply hBall
    rw [mem_ball, dist_eq_norm, add_comm x z, add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hz
  have hLine (a v : E) (t : ℂ) (ht : a + t • v ∈ ball 0 r) :
      AnalyticAt ℂ (fun u : ℂ => g (a + u • v)) t := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hc : Continuous (fun u : ℂ => a + u • v) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ht)] with u hu
    obtain ⟨d, hd⟩ := hDir (x + (a + u • v)) (hSub hu) v
    have hShift : HasDerivAt (fun s : ℂ => s - u) 1 u := (hasDerivAt_id u).sub_const u
    have h := hd.scomp_of_eq u hShift (sub_self u).symm
    have he (s : ℂ) : x + (a + u • v) + (s - u) • v = x + (a + s • v) := by
      rw [sub_smul]
      abel
    simpa only [Function.comp_def, he, one_smul, g] using h.differentiableAt
  obtain ⟨d, hd, _⟩ :=
    item4Physical_hasFDerivAt_zero_of_boundedAnalyticLines g hr
      (fun z hz => hM _ (hSub hz)) hLine
  have hShift : HasFDerivAt (fun z : E => z - x) (ContinuousLinearMap.id ℂ E) x :=
    (hasFDerivAt_id x).sub_const x
  have hd' : HasFDerivAt g d (x - x) := by simpa only [sub_self] using hd
  have h := hd'.comp (f := fun z : E => z - x) x hShift
  have he (z : E) : x + (z - x) = z := by abel
  have hf : HasFDerivAt f d x := by
    simpa only [Function.comp_def, g, he, ContinuousLinearMap.comp_id] using h
  exact hf.differentiableAt.hasFDerivAt

/-- Local bounds and complex directional derivatives at every point of
the physical ball give a Fréchet derivative at each point. This uses all
affine line restrictions through the ball, including shifted ones. -/
theorem item4Physical_hasFDerivAt_of_boundedDirections
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) {R M : ℝ} (hM : ∀ x ∈ ball (0 : E) R, ‖f x‖ ≤ M)
    (hDir : ∀ x ∈ ball (0 : E) R, ∀ v : E,
      ∃ d : F, HasDerivAt (fun t : ℂ => f (x + t • v)) d 0) :
    ∀ x ∈ ball (0 : E) R, HasFDerivAt f (fderiv ℂ f x) x :=
  item4Physical_hasFDerivAt_of_boundedDirections_on_open f _ isOpen_ball hM hDir

end TiltedIsing.Impl.RG.Packet3
