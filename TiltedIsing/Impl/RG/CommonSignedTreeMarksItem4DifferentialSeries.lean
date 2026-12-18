-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalLift

import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # The ordinary derivative and signed marked series on the common lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

variable {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}

local notation "E" => Item4EndpointCoordinates D.p Qin J
local notation "X" => JetKernelTreeFullSpace D.p Qout

private theorem item4Tsum_hasFDerivAt
    (F : Item4RootIx J → E → X) {R r : ℝ} (hr : r ≤ R)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (e : Item4RootIx J → ℝ) (he : Summable e)
    (hE : ∀ x ∈ ball (0 : E) r, ∀ i, ‖F i x‖ ≤ e i ∧ ‖fderiv ℂ (F i) x‖ ≤ e i)
    {x : E} (hx : x ∈ ball 0 r) :
    HasFDerivAt (fun y => ∑' i, F i y) (∑' i, fderiv ℂ (F i) x) x := by
  apply hasFDerivAt_tsum_of_isPreconnected he isOpen_ball
    (convex_ball (0 : E) r).isPreconnected
  · exact fun i y hy =>
      ((hF i).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr hy))).hasFDerivAt
  · exact fun i y hy => (hE y hy i).2
  · exact hx
  · exact Summable.of_norm_bounded he (fun i => (hE x hx i).1)
  · exact hx

/-- Differentiate the ordinary signed sums on the normal reserve. This
provides the ordinary derivative series used to check the birth series
coefficient by coefficient at each observation shell. -/
theorem Item4Pencil.NormalReserve.hasFDerivAt_ordinary
    {P : Item4Pencil D} {L : Item4Lift D Qin Qout J} {R r : ℝ}
    (h : P.NormalReserve L R r) (hr : r ≤ R) {x : E} (hx : x ∈ ball 0 r) :
    HasFDerivAt L.action (∑' i, fderiv ℂ (L.value i) x) x ∧
    HasFDerivAt L.remainder (∑' i, fderiv ℂ (L.trim i) x) x := by
  obtain ⟨hF, _, e, he, hE⟩ := h
  have he₀ := he.comp_injective (i := Sum.inl) Sum.inl_injective
  constructor
  · apply item4Tsum_hasFDerivAt L.value hr (fun i => (hF i).1) _ he₀ _ hx
    intro y hy i
    have h := (hE y hy).2.2.1 i
    dsimp only [Function.comp_apply]
    constructor <;> linarith [norm_nonneg (L.trim i y), norm_nonneg (fderiv ℂ (L.trim i) y),
      norm_nonneg (L.value i y), norm_nonneg (fderiv ℂ (L.value i) y)]
  · apply item4Tsum_hasFDerivAt L.trim hr (fun i => (hF i).2) _ he₀ _ hx
    intro y hy i
    have h := (hE y hy).2.2.1 i
    dsimp only [Function.comp_apply]
    constructor <;> linarith [norm_nonneg (L.trim i y), norm_nonneg (fderiv ℂ (L.trim i) y),
      norm_nonneg (L.value i y), norm_nonneg (fderiv ℂ (L.value i) y)]

/-- Absolute convergence of the marked operators lifts a signed kernel
identity for the action to a sum in the actual outgoing Banach space. -/
theorem Item4Pencil.NormalReserve.hasSum_markedAction_of_signed
    {P : Item4Pencil D} {L : Item4Lift D Qin Qout J} {R r : ℝ}
    (h : P.NormalReserve L R r) {x : E} (hx : x ∈ ball 0 r) (v : E)
    (hAction : (fderiv ℂ L.action x v).val = JetKernel.tsum (P.mark x v)) :
    HasSum (fun a => L.marked a x v) (fderiv ℂ L.action x v) := by
  obtain ⟨_, _, e, he, hE⟩ := h
  have he₁ := he.comp_injective (i := Sum.inr) Sum.inr_injective
  have heV : Summable (fun a => e (.inr a) * ‖v‖) := he₁.mul_right _
  have hM a := (hE x hx).2.2.2 a
  have hA : Summable (fun a => ‖L.marked a x v‖) := heV.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun a => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (norm_nonneg (L.trimMarked a x))).trans (hM a).2) (norm_nonneg _)))
  have hAeq : (∑' a, L.marked a x v) = fderiv ℂ L.action x v := by
    apply Subtype.ext
    rw [jetKernelTreeFullSpace_tsum_val Qout _ hA, hAction]
    exact congrArg JetKernel.tsum (funext fun a => ((hM a).1 v).1)
  exact hAeq ▸ hA.of_norm.hasSum

end TiltedIsing.Impl.RG.Packet3
