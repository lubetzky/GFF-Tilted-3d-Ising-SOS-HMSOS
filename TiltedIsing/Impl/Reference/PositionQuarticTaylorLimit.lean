-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticTaylorError
public import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import TiltedIsing.Impl.Reference.PositionRowContactLimit

/-! # Matching the ordinary plane quartic to the prescribed history -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- Convergence of the signed Taylor contact and vanishing normalized
mesh error identify the canonical ordinary plane quartic. -/
theorem nativePositionPlaneQuartic_eq_prescribed_of_normalized_error
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hζ : nativeDivisor D g (j+1) ≠ 0) (b : {L : ℝ // 0 < L} → ℂ) (bp : ℂ) :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let ζ := nativeDivisor D g (j+1)
    let Δ : ℂ := Q.sqrtDisc
    let q (L : ℝ) := (finiteLocalValues c L
      (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g (j+1) L)).quartic
    let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
    Tendsto (fun L => ζ⁻¹ ^ 2 * q L.val - Δ^2 * b L) l (𝓝 0) →
    Tendsto b l (𝓝 bp) →
    Tendsto q atTop (𝓝 (Δ^2 * (ζ^2 * bp))) ∧
      bp = nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr nativePositionLocalQuarticColors) := by
  intro c Q ζ Δ q l hError hContact
  have hNorm : Tendsto (fun L : {L : ℝ // 0 < L} => ζ⁻¹ ^ 2 * q L.val)
      l (𝓝 (Δ^2 * bp)) := by
    have h := hError.add (hContact.const_mul (Δ^2))
    rw [zero_add] at h
    exact h.congr fun L => sub_add_cancel (ζ⁻¹ ^ 2 * q L.val) (Δ^2 * b L)
  have hRawSub : Tendsto (fun L : {L : ℝ // 0 < L} => q L.val)
      l (𝓝 (Δ^2 * (ζ^2 * bp))) := by
    have hScale : ζ^2 * (Δ^2 * bp) = Δ^2 * (ζ^2 * bp) := mul_left_comm ..
    have h := hNorm.const_mul (ζ^2)
    rw [hScale] at h
    apply h.congr
    intro L
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, one_mul]
  have hRaw : Tendsto q atTop (𝓝 (Δ^2 * (ζ^2 * bp))) := by
    refine (tendsto_dite_pos_of_subtype hRawSub).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [dite_eq_left hL]
  refine ⟨hRaw, ?_⟩
  rw [nativePositionPrescribedOrdinaryContacts_quartic_eq_of_raw_limit D g (j+1)
    (ζ^2 * bp) hRaw, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
