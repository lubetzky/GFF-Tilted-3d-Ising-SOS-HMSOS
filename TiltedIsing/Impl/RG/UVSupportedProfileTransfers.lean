-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProfileSampleMass
import TiltedIsing.Impl.RG.PlaneShellCard
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.Tactic

/-! # The sampled Fourier labels of a supported profile -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters
open scoped SchwartzMap

/-- At a fixed positive period, the sampled Fourier transfers of a
 profile list supported in a bounded momentum ball lie in a common
finite set. This set is independent of the density calibration. -/
theorem packet9UV_exists_finiteTransfers_of_fourierSupported
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) {m : ℕ} {r : ℝ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)} (hJ : Packet9FourierSupportedIn r J) :
    ∃ B : Finset (ℤ × ℤ), ∀ (d : ℤˣ → ℂ) i w n, n ∉ B →
      packet9BareProfileFourier J d i w (packet8UVTransfer D L n) = 0 := by
  let P := packet7C3Parameters D
  let A := P.chartLinearEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let s := 2 * Real.pi / L
  have hs : 0 < s := by dsimp [s]; positivity
  let k : ℤ := ⌈‖A‖ * max r 0 / s⌉
  refine ⟨Finset.Icc (-k) k ×ˢ Finset.Icc (-k) k, ?_⟩
  intro d i w n hn
  let q := packet8UVTransfer D L n
  have hq : r ≤ planeNorm q := by
    by_contra! h
    let x : ℝ × ℝ := ((n.1 : ℝ), (n.2 : ℝ))
    have ha : A q = s • x := by
      change P.chartInv (P.chart (s * (n.1 : ℝ), s * (n.2 : ℝ))) = _
      exact P.chartInv_chart _
    have hnorm : ‖A q‖ ≤ ‖A‖ * max r 0 :=
      (A.le_opNorm q).trans (mul_le_mul_of_nonneg_left
        ((norm_le_planeNorm q).trans (h.le.trans (le_max_left _ _))) (norm_nonneg _))
    rw [ha, norm_smul, Real.norm_of_nonneg hs.le] at hnorm
    have hscaled : ‖x‖ ≤ ‖A‖ * max r 0 / s :=
      (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hnorm)
    have hk : ‖x‖ ≤ (k : ℝ) :=
      hscaled.trans (Int.le_ceil _)
    have hcoord (a : ℤ) (ha : ‖(a : ℝ)‖ ≤ ‖x‖) : a ∈ Finset.Icc (-k) k := by
      have hAbs : |(a : ℝ)| ≤ (k : ℝ) := by simpa only [Real.norm_eq_abs] using ha.trans hk
      obtain ⟨hlo, hhi⟩ := abs_le.mp hAbs
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    exact hn (Finset.mem_product.mpr ⟨hcoord n.1 (norm_fst_le x),
      hcoord n.2 (norm_snd_le x)⟩)
  unfold packet9BareProfileFourier
  rw [hJ i (decide (w = 1)) q hq, mul_zero]

end TiltedIsing.Impl.RG.Weak51
