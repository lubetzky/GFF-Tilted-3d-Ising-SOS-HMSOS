-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTransfer
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCalculus
import TiltedIsing.Impl.RG.CommonSignedTreeMarksBetaReadoutDerivative
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # Pullback of the signed action and fixed remainder at each base point -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Asymptotics
open scoped Topology

/-- The data of a rebased item-4 pencil and its first-order contact in
the outgoing norm with one directional restriction of the physical maps. -/
structure Item4PhysicalContact (D : KernelChart) (Qin Qout : JetKernelTreeNormParameters)
    (J : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B R : E → JetKernelTreeFullSpace D.p Qout)
    (rWide r δ κ b C : ℝ) (x v : E) where
  pencil : Item4Pencil D
  lift : Item4Lift D Qin Qout J
  base : Item4EndpointCoordinates D.p Qin J
  direction : Item4EndpointCoordinates D.p Qin J
  base_mem : base ∈ ball 0 r
  normal : pencil.NormalReserve lift rWide r
  differential : pencil.HasDifferential lift r
  birth : pencil.BirthDifferential lift r δ κ b C
  action_base : B x = lift.action base
  remainder_base : R x = lift.remainder base
  action_contact :
    (fun t : ℂ => B (x + t • v) - lift.action (base + t • direction)) =o[𝓝 0] id
  remainder_contact :
    (fun t : ℂ => R (x + t • v) - lift.remainder (base + t • direction)) =o[𝓝 0] id

/-- First-order Banach contact transfers the tangent line derivative. -/
theorem item4Physical_directional_of_contact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {g : E → F} {d : E →L[ℂ] F} {y v : E}
    (hg : HasFDerivAt g d y) (h₀ : f 0 = g y)
    (h : (fun t : ℂ => f t - g (y + t • v)) =o[𝓝 0] id) :
    HasDerivAt f (d v) 0 := by
  have hLine : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y)
  have hG := hg.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hErr : HasDerivAt (fun t : ℂ => f t - g (y + t • v)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, zero_smul, add_zero, h₀, sub_self, smul_zero, sub_zero]
    exact h
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using hErr.fun_add hG

/-- Assemble the physical Fréchet and signed conclusions, given local
boundedness and a rebased contact at every physical point. The covariance
contact is measured in the two outgoing norms. The divisor appears
only in the final beta chain rule. -/
theorem KernelChart.item4Physical_pullback_of_rebasedContact
    (D : KernelChart) (Qin Qout : JetKernelTreeNormParameters) (J : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B R : E → JetKernelTreeFullSpace D.p Qout) (zOut lambdaIn : E → ℂ)
    {radius M rWide r δ κ b C : ℝ}
    (hκ : 0 < Qout.κ) (hb : 1 ≤ Qout.ρ)
    (hBound : ∀ x ∈ ball (0 : E) radius, ‖B x‖ ≤ M ∧ ‖R x‖ ≤ M)
    (hRef : ∀ x ∈ ball (0 : E) radius,
      DifferentiableAt ℂ zOut x ∧ DifferentiableAt ℂ lambdaIn x ∧ 1 + zOut x ≠ 0)
    (hContact : ∀ x ∈ ball (0 : E) radius, ∀ v : E,
      Nonempty (Item4PhysicalContact D Qin Qout J B R rWide r δ κ b C x v)) :
    let l x := ((B x).val.localReadout Qout.s).quartic
    let beta x := quarticIncrement (l x) (zOut x) (lambdaIn x)
    ∀ x ∈ ball (0 : E) radius,
      (R x).val = D.rem (J + 1) (B x).val ∧
      HasFDerivAt B (fderiv ℂ B x) x ∧ HasFDerivAt R (fderiv ℂ R x) x ∧
      HasFDerivAt l (fderiv ℂ l x) x ∧ HasFDerivAt beta (fderiv ℂ beta x) x ∧
      ∀ v : E, ∃ T : Item4PhysicalContact D Qin Qout J B R rWide r δ κ b C x v,
        HasSum (fun a => T.lift.marked a T.base T.direction) (fderiv ℂ B x v) ∧
        HasSum (fun a => T.lift.trimMarked a T.base T.direction) (fderiv ℂ R x v) ∧
        HasSum (fun a => (((T.lift.marked a T.base T.direction).val).localReadout Qout.s).quartic)
          (fderiv ℂ l x v) ∧
        (∀ a, (T.lift.marked a T.base T.direction).val = T.pencil.mark T.base T.direction a ∧
          (T.lift.trimMarked a T.base T.direction).val =
            D.rem (J + 1) (T.pencil.mark T.base T.direction a)) ∧
        (∀ k : Fin (J + 1), T.pencil.RestrictedMass T.base T.direction δ κ b C k) ∧
        fderiv ℂ beta x v =
          ((1 + zOut x)^2)⁻¹ * fderiv ℂ l x v -
          (2 * l x / (1 + zOut x)^3) * fderiv ℂ zOut x v -
          fderiv ℂ lambdaIn x v := by
  intro l beta
  have hAtB := item4Physical_hasFDerivAt_of_boundedDirections B (fun x hx => (hBound x hx).1)
    (by
      intro x hx v
      obtain ⟨T⟩ := hContact x hx v
      have h₀ : (fun t : ℂ => B (x + t • v)) 0 = T.lift.action T.base := by
        simpa only [zero_smul, add_zero] using T.action_base
      exact ⟨_, item4Physical_directional_of_contact
        (T.differential T.base T.base_mem).1 h₀ T.action_contact⟩)
  have hAtR := item4Physical_hasFDerivAt_of_boundedDirections R (fun x hx => (hBound x hx).2)
    (by
      intro x hx v
      obtain ⟨T⟩ := hContact x hx v
      have h₀ : (fun t : ℂ => R (x + t • v)) 0 = T.lift.remainder T.base := by
        simpa only [zero_smul, add_zero] using T.remainder_base
      exact ⟨_, item4Physical_directional_of_contact
        (T.differential T.base T.base_mem).2.1 h₀ T.remainder_contact⟩)
  obtain ⟨_, F, _, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Qout hκ hb
  let G : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  let read : JetKernelTreeFullSpace D.p Qout →L[ℂ] ℂ := G.comp F
  have hRead (A : JetKernelTreeFullSpace D.p Qout) :
      read A = (A.val.localReadout Qout.s).quartic := by
    change G (F A) = _
    rw [hF]
    rfl
  intro x hx
  have hB := hAtB x hx
  have hR := hAtR x hx
  have hl : HasFDerivAt l (read.comp (fderiv ℂ B x)) x := by
    simpa only [Function.comp_def, hRead, l] using read.hasFDerivAt.comp x hB
  obtain ⟨hz, hLambda, hζ⟩ := hRef x hx
  have hβ := quarticIncrement_hasFDerivAt_of_readouts
    hl.differentiableAt.hasFDerivAt hz.hasFDerivAt hLambda.hasFDerivAt hζ
  change HasFDerivAt beta _ x at hβ
  have hTrimEq : (R x).val = D.rem (J + 1) (B x).val := by
    obtain ⟨T⟩ := hContact x hx 0
    obtain ⟨_, _, _, _, hN⟩ := T.normal
    rw [T.action_base, T.remainder_base, (hN T.base T.base_mem).1]
    exact (hN T.base T.base_mem).2.1
  refine ⟨hTrimEq, hB, hR, hl.differentiableAt.hasFDerivAt, hβ.differentiableAt.hasFDerivAt, ?_⟩
  intro v
  obtain ⟨T⟩ := hContact x hx v
  obtain ⟨hSum, hTrim, hMarks, hMass⟩ := T.pencil.hasSum_physical_of_tangentContact
    T.lift T.normal T.differential T.birth T.base_mem hB hR
    T.action_base T.remainder_base T.action_contact T.remainder_contact
  refine ⟨T, hSum, hTrim, ?_, hMarks, hMass, ?_⟩
  · simpa only [hRead, hl.fderiv, ContinuousLinearMap.comp_apply] using read.hasSum hSum
  · rw [hβ.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

end TiltedIsing.Impl.RG.Packet3
