-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellPosition
public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellCutoff
import Mathlib.Tactic

/-! # The two cutoff limits of each actual absorbed shell line -/

public section

open Filter
open scoped Topology InnerProductSpace

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

/-- Period-removed absorbed shell at a supplied scalar. -/
@[expose] noncomputable def o4SpatialAbsorbedPlanarKernel
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℂ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  let s := D.shell.dStar.val
  let P := gmt20MatchingParameters D
  (s : ℂ)⁻¹ * shellInverseFourierInterpolation
    (P.shellMultiplier (gmt20MatchingRadius D) j z (if ω then 1 else -1)) (-(s⁻¹ • x))

/-- The absorbed planar shell is Lipschitz in the scalar in the
closed half-disc, uniformly before the scale, chart and displacement
are chosen. This follows by taking the fixed-cutoff period limits of
the Gram estimate for the difference. -/
theorem o4SpatialAbsorbedPlanarKernel_sub_le
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (j : ℕ) (z w : ℂ) (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (ω : Bool) (x : ℝ × ℝ) :
    ‖o4SpatialAbsorbedPlanarKernel D j z ω x - o4SpatialAbsorbedPlanarKernel D j w ω x‖ ≤
      (4*‖z-w‖)*(1000*(2 : ℝ)^(-(j : ℤ))) := by
  have hZ := o4SpatialAbsorbedShell_period_tendsto D hχ 0 j z hz ω x
  have hW := o4SpatialAbsorbedShell_period_tendsto D hχ 0 j w hw ω x
  apply le_of_tendsto (hZ.sub hW).norm
  let s := D.shell.dStar.val
  have hs : 0 < s := D.shell.dStar.property
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop s⁻¹] with L hL hL₁
  simp only [Pi.sub_apply, dite_eq_left hL]
  let S := s*L
  let hS : 0 < S := mul_pos hs hL
  have hS₁ : 1 ≤ S := by
    calc
      1 = s*s⁻¹ := (mul_inv_cancel₀ hs.ne').symm
      _ ≤ S := mul_le_mul_of_nonneg_left hL₁ hs.le
  obtain ⟨A,B,hAB,hA,hB⟩ := o4SpatialAbsorbedShell_difference_gram S hS hS₁ 0 (-(j : ℤ)) ω z w hz hw
  have he := hAB x 0
  dsimp only at he
  rw [sub_zero] at he
  change ‖o4SpatialWeightedShellKernel S hS 0 (-(j : ℤ)) ω
      (o4SpatialAbsorptionFactor (-(j : ℤ)) z) x -
    o4SpatialWeightedShellKernel S hS 0 (-(j : ℤ)) ω
      (o4SpatialAbsorptionFactor (-(j : ℤ)) w) x‖ ≤ _
  rw [he]
  refine (norm_inner_le_norm (𝕜 := ℂ) (A x) (B 0)).trans ?_
  nlinarith only [hA x,hB (0 : ℝ × ℝ),sq_nonneg (‖A x‖-‖B 0‖)]

/-- At every absorbed scale, the actual scalar history supplies
both nested limits of the spatial propagator. The limit in the UV
cutoff uses the ordinary scalar cutoff limit at the same coupling. -/
theorem o4SpatialAbsorbedShell_limits_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} (hχ : D.shell.chi = honeycombShellCutoff) {g : ℝ}
    (H : O4ReferenceOrdinaryCutoffControl D g) (j : ℕ) (hj : j ≠ 0) :
    let s := D.shell.dStar.val
    let z N := (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)
    ∃ Z : ℂ, ‖Z‖ ≤ 1/2 ∧ Tendsto z atTop (𝓝 Z) ∧
      ∀ (ω : Bool) (x : ℝ × ℝ),
        (∀ N, Tendsto (fun L : ℝ => if hL : 0 < L then
          o4SpatialWeightedShellKernel (s*L) (mul_pos D.shell.dStar.property hL) N (-(j : ℤ)) ω
            (o4SpatialAbsorptionFactor (-(j : ℤ)) (z N)) x else 0) atTop
          (𝓝 (o4SpatialAbsorbedPlanarKernel D j (z N) ω x))) ∧
        Tendsto (fun N => o4SpatialAbsorbedPlanarKernel D j (z N) ω x) atTop
          (𝓝 (o4SpatialAbsorbedPlanarKernel D j Z ω x)) := by
  intro s z
  obtain ⟨Z,hZ,hlim,_⟩ := o4GaussianAbsorbedShell_cutoffTendsto_of_ordinaryCutoffControl H j hj
  have hz (N : ℕ) : ‖z N‖ ≤ 1/2 := (H.scalarReserve N j hj).le
  refine ⟨Z,hZ,hlim,fun ω x => ⟨fun N =>
    o4SpatialAbsorbedShell_period_tendsto D hχ N j (z N) (hz N) ω x,?_⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N =>
    o4SpatialAbsorbedPlanarKernel_sub_le D hχ j (z N) Z (hz N) hZ ω x) ?_
  simpa only [sub_self,norm_zero,mul_zero,zero_mul] using
    (((hlim.sub_const Z).norm.const_mul 4).mul_const (1000*(2 : ℝ)^(-(j : ℤ))))

end TiltedIsing.Impl.RG
