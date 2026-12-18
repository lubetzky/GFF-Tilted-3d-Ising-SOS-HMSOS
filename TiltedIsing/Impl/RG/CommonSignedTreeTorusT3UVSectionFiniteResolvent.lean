-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionKernelResolvent
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse
import Mathlib.Tactic

/-! # Finite-section inverse entries converge to the plane resolvent kernel

For a plane kernel `f` with `∑ ‖f‖ ≤ r < 1`, the entries of the inverse of the finite-section matrix
`1 + (f (x - y))_{x,y ∈ V}` converge, along the exhaustion of `Pt` by finite sets, to the entries
`ρ (x - y)` of the Neumann resolvent kernel `ρ = ∑ₙ (-f)^{⋆n}`. The proof is the row-mass
engine `vacuumPlanar_spatialInverse_tendsto_of_rowMass` applied to the indicator column; the limit
equation is the identity `ρ = δ - f ⋆ ρ` of the resolvent kernel. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology Matrix Classical

/-- The row sums of the translation-invariant matrix of `f` are those of `f`. -/
theorem uvKernel_rowMass_le {f : Pt → ℂ} (hf : Summable fun z => ‖f z‖) {r : ℝ}
    (hr : ∑' z, ‖f z‖ ≤ r) (x : Pt) :
    Summable (fun y => ‖f (x - y)‖) ∧ ∑' y, ‖f (x - y)‖ ≤ r := by
  let e : Pt ≃ Pt := (Equiv.neg Pt).trans (Equiv.addLeft x)
  refine ⟨(e.summable_iff (f := fun z => ‖f z‖)).mpr hf, ?_⟩
  have h : ∑' y, ‖f (x - y)‖ = ∑' z, ‖f z‖ :=
    e.tsum_eq (fun z => ‖f z‖)
  rw [h]
  exact hr

/-- The finite-section inverse entries converge to the plane resolvent kernel. -/
theorem uvKernel_finiteSection_inverse_tendsto {f : Pt → ℂ} (hf : Summable fun z => ‖f z‖)
    {r : ℝ} (hr : ∑' z, ‖f z‖ ≤ r) (hr1 : r < 1) (x y : Pt) :
    Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then
        if hy : y ∈ V then
          (1 + Matrix.of (fun a b : V => f (a.val - b.val)))⁻¹ ⟨x, hx⟩ ⟨y, hy⟩
        else 0
      else 0)
      atTop (𝓝 (uvKernelRes (fun z => -f z) (x - y))) := by
  have hr0 : 0 ≤ r := (tsum_nonneg fun _ => norm_nonneg _).trans hr
  have hneg : Summable fun z => ‖(-f z : ℂ)‖ := by simpa using hf
  have hnegr : ∑' z, ‖(-f z : ℂ)‖ ≤ r := by simpa using hr
  obtain ⟨hρ, hρm⟩ := uvKernelRes_l1 hneg hnegr hr1
  set ρ := uvKernelRes (fun z => -f z) with hρdef
  have hM : 1 ≤ (1 - r)⁻¹ := by
    rw [one_le_inv₀ (sub_pos.mpr hr1)]
    linarith
  have hρb (z : Pt) : ‖ρ z‖ ≤ (1 - r)⁻¹ :=
    ((hρ.le_tsum z (fun _ _ => norm_nonneg _))).trans hρm
  let b : Pt → ℂ := fun x => if x = y then 1 else 0
  let v : Pt → ℂ := fun x => ρ (x - y)
  have hb (x : Pt) : ‖b x‖ ≤ (1 - r)⁻¹ := by
    simp only [b]
    split_ifs
    · simpa using hM
    · simp only [norm_zero]; linarith
  have hv (x : Pt) : v x = b x - ∑' y', f (x - y') * v y' := by
    have h : ρ (x - y) = uvKernelDelta (x - y) + uvKernelConv (fun z => -f z) ρ (x - y) :=
      uvKernelRes_eq hneg hnegr hr1 (x - y)
    have hconv : uvKernelConv (fun z => -f z) ρ (x - y) = -∑' y', f (x - y') * ρ (y' - y) := by
      unfold uvKernelConv
      rw [← tsum_neg]
      rw [← (Equiv.addRight y).tsum_eq (fun y' => -(f (x - y') * ρ (y' - y)))]
      refine tsum_congr fun u => ?_
      simp only [Equiv.coe_addRight]
      rw [show x - y - u = x - (u + y) by abel, add_sub_cancel_right]
      ring
    have hδ : uvKernelDelta (x - y) = b x := by
      simp only [uvKernelDelta, b, sub_eq_zero]
    simp only [v]
    rw [h, hconv, hδ]
    ring
  have hrows : ∀ x, Summable fun y' => ‖f (x - y')‖ := fun x => (uvKernel_rowMass_le hf hr x).1
  have hm : ∀ x, ∑' y', ‖f (x - y')‖ ≤ r := fun x => (uvKernel_rowMass_le hf hr x).2
  have hlim := (vacuumPlanar_spatialInverse_tendsto_of_rowMass (fun x y' => f (x - y')) b v hr0 hr1
    (by linarith) (fun x => (hrows x).of_norm.norm) hm hb (fun z => hρb (z - y)) hv).2 x
  refine hlim.congr fun V => ?_
  by_cases hx : x ∈ V
  · by_cases hy : y ∈ V
    · simp only [hx, hy, dite_true]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨y, hy⟩ : V)]
      · simp only [b, ite_true, mul_one]
        rfl
      · intro j _ hj
        have : j.val ≠ y := fun h => hj (Subtype.ext h)
        simp [b, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hx, hy, dite_true, dite_false]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : j.val ≠ y := fun h => hy (h ▸ j.property)
      simp [b, this]
  · simp [hx]

end TiltedIsing.Impl.RG.Packet3

