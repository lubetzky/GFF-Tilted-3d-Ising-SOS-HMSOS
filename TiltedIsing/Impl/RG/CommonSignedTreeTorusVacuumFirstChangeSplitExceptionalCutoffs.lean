-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional
import Mathlib.Tactic

/-! # Unmixed rows at the first exceptional torus endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal Classical

/-- Each exceptional input has its unique first large endpoint and one
of the two original absorbed cutoffs. The full native determinant is
evaluated at that cutoff. -/
abbrev PhysicalVacuumExceptionalCutoffIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) {E : Finset CoefficientRgEdge} {k m : ℕ}
    (word : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1)) :=
  Σ i : {i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0 //
      VacuumTorusAllocationIncident word owner i.1}, VacuumFirstExceptionalEndpoint D i.val.1

/-- The marked exceptional endpoint uses the original native row and
the sign of its cutoff. It has the same allocation and contractions
as the original on-site history. -/
@[expose] noncomputable def physicalVacuumExceptionalCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) (j : Fin 2)
    (i : PhysicalVacuumExceptionalCutoffIndex D T word owner) : ℂ :=
  (if j = 1 then 1 else -1) * physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist
    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j) word i.1.val owner

/-- Summing the two unmixed exceptional rows restores the old signed
sum at the given history, allocation and first exceptional endpoint. -/
theorem physicalVacuumExceptionalCutoffRow_sum_eq_changes
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) (i : PhysicalVacuumExceptionalCutoffIndex D T word owner) :
    (∑ j, physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r word owner j i) =
      ∑ c, physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
        (.exceptional i.1.val owner i.1.property i.2 c) := by
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites
  let f (j : Fin 2) := physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist (C j) word i.1.val owner
  have hsum : (∑ j : Fin 2, (if j = 1 then (1 : ℂ) else -1) * f j) = f 1 - f 0 := by
    rw [Fin.sum_univ_two]
    simp [sub_eq_add_neg, add_comm]
  calc
    _ = f 1 - f 0 := hsum
    _ = _ := (physicalVacuumAllocatedChange_sum_eq_cutoffSub D β ξ hT cut G.twist
      C word i.1.val owner).symm

/-- The exceptional size is spent once at the first large endpoint.
The cutoff row retains its own determinant on the reserved side. -/
theorem physicalVacuumExceptionalCutoffRow_mass_le_reserved
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) (j : Fin 2)
    (i : PhysicalVacuumExceptionalCutoffIndex D T word owner) {σ : ℝ} (hσ : 0 ≤ σ) :
    let row := physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist
      (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j) word i.1.val owner
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    ‖physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r word owner j i‖ ≤
      Real.exp (-σ*g*(T.scale : ℝ)) * ((∏ v, Real.exp (σ*vacuumTorusInputSize (i.1.val.1 v))) * ‖row‖) := by
  intro row g
  have hrow : ‖physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r word owner j i‖ = ‖row‖ := by
    change ‖(if j = 1 then (1 : ℂ) else -1) * row‖ = ‖row‖
    by_cases hj : j = 1 <;> simp [hj]
  obtain ⟨P,hP,hsize⟩ := i.2.property.1
  have hlarge : g * (T.scale : ℝ) ≤ ∑ v, vacuumTorusInputSize (i.1.val.1 v) := by
    refine hsize.trans ?_
    have h := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin (k+1))))
      (f := fun v => vacuumTorusInputSize (i.1.val.1 v))
      (fun v _ => by cases i.1.val.1 v <;> simp [vacuumTorusInputSize])
      (Finset.mem_univ i.2.val)
    rw [hP] at h
    exact h
  rw [hrow, ← mul_assoc, ← Real.exp_sum, ← Real.exp_add]
  apply le_mul_of_one_le_left (norm_nonneg _)
  apply Real.one_le_exp
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hlarge hσ]

end TiltedIsing.Impl.RG.Packet3

