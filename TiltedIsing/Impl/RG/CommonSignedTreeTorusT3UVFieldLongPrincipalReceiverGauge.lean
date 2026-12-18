-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingNativeWord
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Reciprocal field units cancel on an ordered principal history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem uvPrincipal_emitterGauge_prod {T : RGTorusShape}
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) (u : ℂ) (hu : u ≠ 0) :
    (∏ i : Fin (physicalT3OuterEmittedDegree h),
      if (physicalT3OuterEmittingLabel h i).2 = 0 then u else u⁻¹) = 1 := by
  let colour (i : Fin (physicalT3OuterEmittedDegree h)) := (physicalT3OuterEmittingLabel h i).2
  have hbal : (Finset.univ.filter fun i => colour i = 0).card =
      (Finset.univ.filter fun i => colour i ≠ 0).card :=
    physicalT3_outerEmittedColour_balanced h
  change (∏ i, if colour i = 0 then u else u⁻¹) = 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hbal, ← mul_pow,
    mul_inv_cancel₀ hu, one_pow]

/-- The physical BBF factor is unchanged when reciprocal units are
moved off the ordered receiving legs. -/
theorem uvFieldPrincipalHistoryRow_eq_of_receiverGauge
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {A : Type*} (receive : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
    (u : ℂ) (hu : u ≠ 0) {k d : ℕ} (h : UVNativeFieldHistory T k) (word : Fin d → A) :
    uvFieldPrincipalHistoryRow F β ξ hT cut y C
      (fun p z => (if p.2 = 0 then u else u⁻¹) * receive p z) h word =
    uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h word := by
  by_cases he : d = physicalT3OuterEmittedDegree h.val
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_left he, Finset.prod_mul_distrib,
      uvPrincipal_emitterGauge_prod h.val u hu, one_mul]
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_right he]

/-- The same gauge cancellation holds before the absolute sum over
images, on the literal history carrier and with every length cut intact. -/
theorem uvFieldLongPrincipalImageMass_eq_of_receiverGauge
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {k : ℕ} (V : Finset (UVNativeFieldEndpoint T)) (j : FiniteVolumeJetIndex Γ[T])
    (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (u : ℂ) (hu : u ≠ 0)
    (len : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ) :
    uvFieldLongPrincipalImageMass F β ξ hT cut y C V j S hRoot
      (fun p z => (if p.2 = 0 then u else u⁻¹) * receive p z) len =
    uvFieldLongPrincipalImageMass F β ξ hT cut y C V j S hRoot receive len := by
  unfold uvFieldLongPrincipalImageMass
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun p _ => ?_
  split
  · exact congrArg norm (uvFieldPrincipalHistoryRow_eq_of_receiverGauge F β ξ hT cut y C
      receive u hu h _)
  · rfl

end TiltedIsing.Impl.RG.Packet3
