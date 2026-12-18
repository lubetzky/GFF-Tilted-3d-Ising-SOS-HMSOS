-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellAlgebra
public import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarShell
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPlanarShell
import TiltedIsing.Impl.Reference.NativeUVInputC3TorusShell
import TiltedIsing.Impl.Reference.NativeUVInputC3TopTorusShell
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import Mathlib.Tactic

/-! # Fixed-cutoff real-period limit of the transported C.3 band -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem periodValue_tendsto :
    Tendsto (fun L : {L : ℝ // 1 ≤ L} => L.val) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [eventually_ge_atTop (⟨max 1 x, le_max_left _ _⟩ : {L : ℝ // 1 ≤ L})] with L hL
  exact (le_max_right (1 : ℝ) x).trans hL

private theorem imageSeries_sub_zero_eq (F : ℤ × ℤ → ℂ)
    (hsum : Summable (fun z : {z : ℤ × ℤ // z ≠ 0} => F z)) :
    (∑' z, F z)-F 0 = ∑' z : {z : ℤ × ℤ // z ≠ 0}, F z := by
  let S : Finset (ℤ × ℤ) := {0}
  let e : {z // z ∉ S} ≃ {z : ℤ × ℤ // z ≠ 0} :=
    { toFun := fun z => ⟨z, fun hz => z.property (Finset.mem_singleton.mpr hz)⟩
      invFun := fun z => ⟨z, fun hz => z.property (Finset.mem_singleton.mp hz)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcompl : Summable (fun z : {z // z ∉ S} => F z) := hsum.comp_injective e.injective
  have hfull : Summable F := (Finset.summable_compl_iff (s := S)).mp hcompl
  have hsplit := hfull.sum_add_tsum_subtype_compl S
  have he : (∑' z : {z // z ∉ S}, F z) = ∑' z : {z : ℤ × ℤ // z ≠ 0}, F z :=
    e.tsum_eq (fun z : {z : ℤ × ℤ // z ≠ 0} => F z)
  rw [← hsplit, show (∑ z ∈ S, F z) = F 0 by simp [S], add_sub_cancel_left, he]

private theorem squarePeriod_spacing (L : ℝ) (hL : 0 ≤ L) (z : ℤ × ℤ) :
    (1/2 : ℝ)*L*momentumNorm (z.1,z.2) ≤ ‖(L*(z.1 : ℝ), L*(z.2 : ℝ))‖ := by
  let u : ℝ × ℝ := (z.1,z.2)
  change (1/2 : ℝ)*L*momentumNorm u ≤ ‖L • u‖
  rw [norm_smul, Real.norm_of_nonneg hL]
  have h₂ : momentumNorm u ≤ 2*‖u‖ := (momentumNorm_le_sqrt_two_mul_productNorm u).trans
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by norm_num)) (norm_nonneg u))
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hL]

private theorem reflectedImages_tendsto (f : (ℝ × ℝ) → ℂ)
    (s A a : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (ha : 0 < a)
    (hdecay : ∀ y, ‖f y‖ ≤ A * Real.exp (-a * Real.sqrt (s * momentumNorm y)))
    (x : ℝ × ℝ) :
    Tendsto (fun L : {L : ℝ // 1 ≤ L} =>
      ∑' z : ℤ × ℤ, referenceDensityTorusImageSign z *
        f (-(x + (L.val * (z.1 : ℝ), L.val * (z.2 : ℝ))))) atTop (𝓝 (f (-x))) := by
  obtain ⟨C,c,hC,hc,htail⟩ := referenceTorus_image_tail_bound
    (E := ℝ × ℝ) a (1/2) 1 ha (by norm_num) (by norm_num)
  have hsmall : Tendsto (fun L : {L : ℝ // 1 ≤ L} =>
      C*A*Real.exp (-c*Real.sqrt (s*L.val))) atTop (𝓝 0) := by
    have hr := Real.tendsto_sqrt_atTop.comp (periodValue_tendsto.const_mul_atTop hs)
    simpa only [zero_mul, mul_zero, Function.comp_apply, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hr.const_mul_atTop hc)).const_mul (C*A)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsmall
  filter_upwards [periodValue_tendsto.eventually_ge_atTop (max s⁻¹ (4*‖x‖))] with L hL'
  have hL : 0 < L.val := zero_lt_one.trans_le L.property
  have hstop : 1 ≤ L.val*s := by
    have h := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hL') hs.le
    rwa [inv_mul_cancel₀ hs.ne'] at h
  have hlocal : ‖x‖ ≤ (1/2 : ℝ)*L.val/2 := by linarith [(le_max_right s⁻¹ _).trans hL']
  let v (z : ℤ × ℤ) : ℝ × ℝ := (L.val*(z.1 : ℝ), L.val*(z.2 : ℝ))
  let F (z : ℤ × ℤ) := referenceDensityTorusImageSign z * f (-(x+v z))
  have hsign (z : ℤ × ℤ) : ‖referenceDensityTorusImageSign z‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  have hf (y : ℝ × ℝ) : ‖f (-y)‖ ≤ A*Real.exp (-a*Real.sqrt (s*‖y‖)) := by
    refine (hdecay (-y)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    have hy : ‖y‖ ≤ momentumNorm (-y) := by simpa only [norm_neg] using momentumProductNorm_le (-y)
    exact mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy hs.le)) (by linarith)
  obtain ⟨hsum,hbd⟩ := htail v L.val s A hL hs hA hstop (squarePeriod_spacing L.val hL.le)
    x hlocal referenceDensityTorusImageSign (fun y => f (-y)) hsign hf
  have hzero : F 0 = f (-x) := by
    simp [F, v, referenceDensityTorusImageSign, show ((0,0) : ℝ × ℝ) = 0 by rfl]
  change ‖(∑' z, F z) - f (-x)‖ ≤ _
  rw [← hzero, imageSeries_sub_zero_eq F hsum]
  exact hbd

/-- Each interior C.3 shell converges on arbitrary real torus sides
to the central image in the reflected Fourier convention. -/
theorem nativeUVC3FiniteShell_realPeriod_tendsto (M : ℕ) (h : ℤ) (hM : h ≤ M)
    (ω : Bool) (x : ℝ × ℝ) :
    Tendsto (fun L : {L : ℝ // 1 ≤ L} =>
      nativeUVC3FiniteShellKernel L (zero_lt_one.trans_le L.property) M h ω x)
      atTop (𝓝 (shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω) (-x))) := by
  obtain ⟨C,a,hC,ha,H⟩ := nativeUVC3ShellPropagator_inverse_fourier_decay
  simp_rw [nativeUVC3FiniteShell_eq_reflected_image _ _ M h hM]
  exact reflectedImages_tendsto _ ((2 : ℝ)^h) (C*(2 : ℝ)^h) a (by positivity)
    (by positivity) ha (H h ω) x

/-- The exact real-dilated partial top has the same real-period limit
without any relabelling of the cutoff. -/
theorem nativeUVC3TopShell_realPeriod_tendsto (t : NativeUVC3TopDilation) (M : ℕ)
    (ω : Bool) (x : ℝ × ℝ) :
    Tendsto (fun L : {L : ℝ // 1 ≤ L} =>
      nativeUVC3TopShellKernel L (zero_lt_one.trans_le L.property) t M ω x)
      atTop (𝓝 (shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t M ω) (-x))) := by
  obtain ⟨C,a,hC,ha,H⟩ := nativeUVC3TopShellPropagator_inverse_fourier_decay ω
  simp_rw [nativeUVC3TopShell_eq_reflected_image]
  exact reflectedImages_tendsto _ ((2 : ℝ)^M) (C*(2 : ℝ)^M) a (by positivity)
    (by positivity) ha (H t M) x

/-- The fixed transported band has the real-period plane limit assembled
from the interior shells and the exact partial top. -/
theorem nativeUVC3TopSpatialBand_realPeriod_tendsto (t : NativeUVC3TopDilation)
    (M h : ℕ) (hh : h ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    Tendsto (fun L : {L : ℝ // 1 ≤ L} =>
      nativeUVC3TopSpatialBand L (zero_lt_one.trans_le L.property) t h M ω x)
      atTop (𝓝 ((∑ n ∈ Finset.range (M-h),
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((M-n : ℕ) : ℤ) ω) (-x)) +
        shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t M ω) (-x))) := by
  have hband (n : ℕ) (hn : n ≤ M) :
      Tendsto (fun L : {L : ℝ // 1 ≤ L} =>
        nativeUVC3SpatialBand L (zero_lt_one.trans_le L.property) ((M-n : ℕ) : ℤ) M ω x)
        atTop (𝓝 (∑ j ∈ Finset.range n,
          shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((M-j : ℕ) : ℤ) ω) (-x))) := by
    induction n with
    | zero =>
        simp [nativeUVC3SpatialBand, nativeUVC3BandMultiplier]
    | succ n ih =>
        have he : ((M-(n+1) : ℕ) : ℤ) = ((M-n : ℕ) : ℤ)-1 := by omega
        simp_rw [he, nativeUVC3SpatialBand_step]
        rw [Finset.sum_range_succ]
        exact (ih (by omega)).add (nativeUVC3FiniteShell_realPeriod_tendsto M _ (by omega) ω x)
  simp_rw [nativeUVC3TopSpatialBand_eq_add _ _ t h M (by exact_mod_cast hh)]
  have H := (hband (M-h) (Nat.sub_le _ _)).add (nativeUVC3TopShell_realPeriod_tendsto t M ω x)
  simpa only [Nat.sub_sub_self hh] using H

end TiltedIsing.Impl.Reference
