-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksDiscEnvelope

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-! # Fréchet differentiation from uniform finite sums of norms -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter Asymptotics Set
open scoped Topology BigOperators

private theorem norm_fderiv_zero_le_of_ball_norm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ x ∈ ball 0 R, ‖f x‖ ≤ M) :
    ‖fderiv ℂ f 0‖ ≤ 2 * M / R := by
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball hf _ hR
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le (f x) (f 0), hM x hx, hM 0 h₀]

private theorem norm_sub_fderiv_zero_le_of_ball_norm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ x ∈ ball 0 R, ‖f x‖ ≤ M)
    (x : E) (hx : x ∈ ball 0 R) :
    ‖f x - f 0 - fderiv ℂ f 0 x‖ ≤ 4 * M * (‖x‖ / R) ^ 2 := by
  let D := fderiv ℂ f 0
  let g (y : E) := f y - f 0 - D y
  have hzero : g 0 = 0 := by simp [g]
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    (hf.sub_const (f 0)).sub D.differentiable.differentiableOn
  have hf₀ := hf.differentiableAt (ball_mem_nhds (0 : E) hR)
  have ht : HasFDerivAt g (0 : E →L[ℂ] F) 0 := by
    have h := (hf₀.hasFDerivAt.sub_const (f 0)).sub D.hasFDerivAt
    change HasFDerivAt g (D - D) 0 at h
    simpa only [sub_self] using h
  have hdiff : (fun y => g y - g 0) =o[𝓝 (0 : E)] (fun y => ‖y - 0‖ ^ (1 : ℕ)) := by
    have he : (fun y => g y - g 0) =o[𝓝 (0 : E)] (fun y => y) := by
      simpa only [zero_apply, sub_zero] using ht.isLittleO
    simpa only [sub_zero, pow_one] using isLittleO_norm_right.mpr he
  have hD := norm_fderiv_zero_le_of_ball_norm f R M hR hf hM
  have hnon : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  have hm : MapsTo g (ball 0 R) (closedBall (g 0) (4 * M)) := by
    intro y hy
    have hyn : ‖y‖ < R := by simpa only [mem_ball, dist_zero_right] using hy
    have hd := (D.le_opNorm y).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have hd' := hd.trans ((mul_le_mul_of_nonneg_left hyn.le (by positivity : 0 ≤ 2 * M / R)).trans_eq
      (div_mul_cancel₀ _ hR.ne'))
    rw [mem_closedBall, hzero, dist_zero_right]
    dsimp only [g]
    linarith [norm_sub_le (f y - f 0) (D y), norm_sub_le (f y) (f 0), hM y hy,
      hM 0 (mem_ball_self hR)]
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hg hm hdiff hx
  simpa only [hzero, dist_zero_right, Nat.reduceAdd, g, D] using h

/-- Uniform bounds on finite sums of Banach-valued holomorphic occurrence
norms on a ball justify a joint Fréchet derivative at its centre.
One-variable envelopes ensure the absolute directional sums, and a uniform
quadratic remainder for finite sums gives the Fréchet limit. The radius and
mass are shared by all finite subsets of the index. -/
theorem hasFDerivAt_tsum_of_finset_ball_mass
    {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : I → E → F) (R M : ℝ) (hR : 0 < R)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 R))
    (hM : ∀ (s : Finset I) x, x ∈ ball 0 R → ∑ i ∈ s, ‖f i x‖ ≤ M) :
    ∃ d : E →L[ℂ] F,
      HasFDerivAt (fun x => ∑' i, f i x) d 0 ∧
      (∀ v, Summable (fun i => ‖fderiv ℂ (f i) 0 v‖) ∧
        HasSum (fun i => fderiv ℂ (f i) 0 v) (d v)) ∧ ‖d‖ ≤ 2 * M / R := by
  let df (i : I) := fderiv ℂ (f i) 0
  have hnon : 0 ≤ M := by simpa using hM ∅ 0 (mem_ball_self hR)
  have hs (x : E) (hx : x ∈ ball (0 : E) R) : Summable (fun i => f i x) :=
    (summable_of_sum_le (fun i => norm_nonneg (f i x)) (fun s => hM s x hx)).of_norm
  have hdf (i : I) : HasFDerivAt (f i) (df i) 0 :=
    ((hf i).differentiableAt (ball_mem_nhds _ hR)).hasFDerivAt
  have hsum (v : E) : Summable (fun i => ‖df i v‖) := by
    let r := R / (2 * (1 + ‖v‖))
    have hr : 0 < r := by dsimp only [r]; positivity
    let g (i : I) (z : ℂ) := f i (z • v)
    have hm : MapsTo (fun z : ℂ => z • v) (closedBall 0 r) (ball (0 : E) R) := by
      intro z hz
      rw [mem_ball, dist_zero_right, norm_smul]
      rw [mem_closedBall, dist_zero_right] at hz
      refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt ?_
      dsimp only [r]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hR.le (norm_nonneg v)]
    have hgd (i : I) : DifferentiableOn ℂ (g i) (closedBall 0 r) :=
      (hf i).comp (differentiable_id.smul_const v).differentiableOn hm
    have hcont (i : I) : DiffContOnCl ℂ (g i) (ball 0 r) :=
      (hgd i).diffContOnCl_ball subset_rfl
    have hfin (s : Finset I) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) :
        ∑ i ∈ s, ‖g i z‖ ≤ M := hM s (z • v) (hm (sphere_subset_closedBall hz))
    obtain ⟨_, ha⟩ := hasDerivAt_tsum_of_finset_disc_mass g r M hr hcont hfin 0
      (mem_ball_self (by positivity))
    have he (i : I) : deriv (g i) 0 = df i v := by
      have hc : HasDerivAt (fun z : ℂ => z • v) v 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const v
      have hf' : HasFDerivAt (f i) (df i) ((0 : ℂ) • v) := by
        rw [zero_smul]
        exact hdf i
      exact (hf'.comp_hasDerivAt 0 hc).deriv
    simpa only [he] using ha
  let fs (s : Finset I) (x : E) := ∑ i ∈ s, f i x
  let ds (s : Finset I) := ∑ i ∈ s, df i
  have hfs (s : Finset I) : DifferentiableOn ℂ (fs s) (ball 0 R) :=
    DifferentiableOn.fun_sum (fun i _ => hf i)
  have hds (s : Finset I) : HasFDerivAt (fs s) (ds s) 0 :=
    HasFDerivAt.fun_sum (fun i _ => hdf i)
  have hFs (s : Finset I) (x : E) (hx : x ∈ ball (0 : E) R) : ‖fs s x‖ ≤ M :=
    (norm_sum_le _ _).trans (hM s x hx)
  have hDs (s : Finset I) : ‖ds s‖ ≤ 2 * M / R := by
    rw [← (hds s).fderiv]
    exact norm_fderiv_zero_le_of_ball_norm (fs s) R M hR (hfs s) (hFs s)
  let D : E →ₗ[ℂ] F := {
    toFun := fun v => ∑' i, df i v
    map_add' := fun x y => by
      simp only [map_add]
      exact (hsum x).of_norm.tsum_add (hsum y).of_norm
    map_smul' := fun z v => by
      simp only [map_smul, RingHom.id_apply]
      exact (hsum v).of_norm.tsum_const_smul z }
  have hD (v : E) : ‖D v‖ ≤ (2 * M / R) * ‖v‖ := by
    have ht := (hsum v).of_norm.hasSum
    apply le_of_tendsto ht.norm
    filter_upwards with s
    change ‖∑ i ∈ s, df i v‖ ≤ _
    rw [← sum_apply]
    exact ((ds s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hDs s) (norm_nonneg _))
  let d := D.mkContinuous (2 * M / R) hD
  have hd (v : E) : HasSum (fun i => df i v) (d v) := (hsum v).of_norm.hasSum
  refine ⟨d, ?_, fun v => ⟨hsum v, hd v⟩, D.mkContinuous_norm_le (by positivity) hD⟩
  apply HasFDerivAt.of_isLittleO
  have hpow : (fun x : E => ‖x‖ ^ (2 : ℕ)) =o[𝓝 (0 : E)] fun x => ‖x - 0‖ := by
    simpa only [sub_zero, Function.comp_def] using (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto tendsto_norm_zero
  refine IsBigO.trans_isLittleO (g := fun x : E => ‖x‖ ^ (2 : ℕ)) ?_ (isLittleO_norm_right.mp hpow)
  apply IsBigO.of_bound (4 * M / R ^ 2)
  filter_upwards [ball_mem_nhds (0 : E) hR] with x hx
  have hz : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hts := (((hs x hx).hasSum.sub (hs 0 hz).hasSum).sub (hd x)).norm
  have hbnd : ‖(∑' i, f i x) - (∑' i, f i 0) - d x‖ ≤ 4 * M * (‖x‖ / R) ^ 2 := by
    apply le_of_tendsto hts
    filter_upwards with s
    have h := norm_sub_fderiv_zero_le_of_ball_norm (fs s) R M hR (hfs s) (hFs s) x hx
    rw [(hds s).fderiv] at h
    simpa only [Finset.sum_sub_distrib, fs, ds, sum_apply] using h
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hbnd.trans_eq (by rw [div_pow]; ring)

end TiltedIsing.Impl.RG.Packet3
