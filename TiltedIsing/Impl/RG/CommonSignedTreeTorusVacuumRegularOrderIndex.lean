-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarCutoffRow
import Mathlib.Tactic

/-! # Match the original regular vacuum order with the full lift carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped Classical

/-- The regular original histories with their labelled allocations, in
the order used for enumerating the complete planar fibres. -/
abbrev VacuumRegularAllocatedHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E) :=
  Σ owner : Fin (m+1) → Fin k, Σ p : VacuumRegularTorusAllocatedTuple D T e owner,
    VacuumTorusTupleHistory p.val

/-- The original regular selection is exactly the base of the complete
lift fibres. The allocation, slot order, tree and contractions are
retained through the reindexing. -/
noncomputable def vacuumRegularAllocatedHistoryEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E) :
    let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 0
    VacuumRegularAllocatedHistory D T (k := k) e ≃
      {z : I × (Fin (m+1) → Fin k) //
        VacuumTorusAllocationIncident e z.2 z.1.1 ∧ VacuumRegularInputs D z.1.1} := by
  intro I
  exact
    { toFun := fun a => ⟨(⟨a.2.1.val,a.2.2⟩,a.1),a.2.1.property.2,a.2.1.property.1⟩
      invFun := fun z => ⟨z.val.2,⟨z.val.1.1,z.property.2,z.property.1⟩,z.val.1.2⟩
      left_inv := by rintro ⟨owner,⟨p,hp⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨⟨p,h⟩,owner⟩,hi,hr⟩; rfl }

/-- The regular cutoff sum on the original torus can be evaluated on
the base of the complete planar fibres. This replaces the two finite
regular tests by their dependent lift carrier without altering any
signed coefficient. -/
theorem physicalVacuumAllocatedCutoffRows_regular_eq_tsum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E) :
    let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 0
    let f := physicalVacuumAllocatedCutoffRow D β ξ hT cut y C e (k := k)
    (∑ i : I, ∑ owner : Fin (m+1) → Fin k,
      @ite ℂ (VacuumTorusAllocationIncident e owner i.1 ∧ VacuumRegularInputs D i.1)
        (Classical.propDecidable _) (f i owner) 0) =
      ∑' a : VacuumRegularAllocatedHistory D T (k := k) e, f ⟨a.2.1.val,a.2.2⟩ a.1 := by
  intro I f
  let A := I × (Fin (m+1) → Fin k)
  let good : Set A := {z | VacuumTorusAllocationIncident e z.2 z.1.1 ∧ VacuumRegularInputs D z.1.1}
  let g (z : A) := f z.1 z.2
  let eqv := vacuumRegularAllocatedHistoryEquiv D T (k := k) e
  have h := eqv.tsum_eq (fun z : good => g z.val)
  change (∑' a : VacuumRegularAllocatedHistory D T (k := k) e, f ⟨a.2.1.val,a.2.2⟩ a.1) =
    ∑' z : good, g z.val at h
  rw [h, tsum_subtype, tsum_fintype, Fintype.sum_prod_type]
  rfl

private theorem sum_selected_difference {I A : Type*} [Fintype I] [Fintype A]
    (good : I → A → Prop) (row left right : I → A → ℂ)
    (h : ∀ i a, row i a = left i a - right i a) :
    (∑ i, ∑ a, @ite ℂ (good i a) (Classical.propDecidable _) (row i a) 0) =
      (∑ i, ∑ a, @ite ℂ (good i a) (Classical.propDecidable _) (left i a) 0) -
        ∑ i, ∑ a, @ite ℂ (good i a) (Classical.propDecidable _) (right i a) 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : good i a <;> simp [hs,h]

/-- The vacuum coefficient of the physical logarithm at a fixed connected
order is the difference of the two regular cutoff sums plus the signed
exceptional part with the first large endpoint distinguished. This is
the torus side of the joint cutoff comparison. -/
theorem physicalTorusNativeVacuumOrder_readout_eq_regularCutoff_and_exceptional
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (k : ℕ) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out
    let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
    let A := VacuumRegularAllocatedHistory D T (k := k+1) e
    let Q (j : Fin 2) (a : A) :=
      physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist (C j) e ⟨a.2.1.val,a.2.2⟩ a.1
    let excluded :=
      ∑ i : I, ∑ owner : Fin (m+1) → Fin (k+1),
        @ite ℂ (VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1)
          (Classical.propDecidable _) (∑' _mark : VacuumFirstExceptionalEndpoint D i.1,
            ∑ c, physicalVacuumAllocatedChange D β ξ hT cut G.twist C e i owner c) 0
    coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 0 (k+1)) e =
      ((∑' a, Q 1 a) - ∑' a, Q 0 a) + excluded := by
  intro C I A Q excluded
  let regular := fun (i : I) (owner : Fin (m+1) → Fin (k+1)) =>
    VacuumTorusAllocationIncident e owner i.1 ∧ VacuumRegularInputs D i.1
  let row (j : Fin 2) (i : I) (owner : Fin (m+1) → Fin (k+1)) :=
    physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist (C j) e i owner
  let selected (j : Fin 2) (i : I) (owner : Fin (m+1) → Fin (k+1)) :=
    @ite ℂ (regular i owner) (Classical.propDecidable _) (row j i owner) 0
  have h : coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 0 (k+1)) e =
      (∑ i : I, ∑ owner : Fin (m+1) → Fin (k+1),
        @ite ℂ (regular i owner) (Classical.propDecidable _)
          (∑ c, physicalVacuumAllocatedChange D β ξ hT cut G.twist C e i owner c) 0) + excluded :=
    physicalTorusNativeVacuumOrder_readout_eq_incidentChanges D β ξ hT G S O cut r out e k
  have hselected (j : Fin 2) : (∑ i : I, ∑ a : Fin (m+1) → Fin (k+1), selected j i a) =
      ∑' a : A, Q j a :=
    physicalVacuumAllocatedCutoffRows_regular_eq_tsum (T := T)
      D β ξ hT cut G.twist (C j) (E := E) (k := k+1) (m := m) e
  rw [h, ← hselected 1, ← hselected 0]
  congr 1
  exact sum_selected_difference regular
    (fun i owner => ∑ c, physicalVacuumAllocatedChange D β ξ hT cut G.twist C e i owner c)
    (row 1) (row 0) (fun i owner =>
      physicalVacuumAllocatedChange_sum_eq_cutoffSub (T := T) D β ξ hT cut G.twist C e i owner)

end TiltedIsing.Impl.RG.Packet3

