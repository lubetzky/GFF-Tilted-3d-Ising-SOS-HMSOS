-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptionalCutoffs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPositiveFieldOrderSums
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations

/-! # The positive-source scalar before the two cutoffs are subtracted -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

/-- The original scalar expansion at one cutoff, with the label allocation
and both factorials still present. This is the torus row used by the
ultraviolet comparison in eq. (5.40) [`eq:finite-source-shell-difference`]. -/
theorem physicalTorusUVSiteLogOrder_readout_eq_allocatedCutoffRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (j : Fin 2) (k : ℕ) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
    coefficientRgSourceTaylorReadout
      (fun X => physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X j (k+1)) e =
      ∑ i : I, ∑ owner : Fin (m+1) → Fin (k+1),
        physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e i owner := by
  intro C I
  let history (i : I) (X : CoefficientRgFiniteSource E) :=
    physicalTorusOuterHistoryRow D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) C (0 : _ →ₗ[ℂ] GeneratorSpace 0) ∅ i
  have hsite : (fun X => physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X j (k+1)) =
      fun X => ∑ i : I, history i X := by
    funext X
    exact physicalVacuumSiteOrder_eq_historySum D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) k C
  have hrow (i : I) : coefficientRgSourceTaylorReadout (history i) e =
      ∑ owner : Fin (m+1) → Fin (k+1), physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e i owner := by
    dsimp only [history]
    rw [physicalTorusOuterHistoryRow_positiveSource_eq_allocations, Finset.mul_sum]
    rfl
  have hDiff (i : I) : ContDiffAt ℂ (m+1) (history i) 0 :=
    (physicalTorusOuterHistoryRow_analyticAt D β ξ hT cut G.twist C (0 : _ →ₗ[ℂ] GeneratorSpace 0) ∅ i 0).contDiffAt
  unfold coefficientRgSourceTaylorReadout
  rw [hsite, iteratedFDeriv_fun_sum_apply (fun i _ => hDiff i)]
  simp only [sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hrow i

/-- At a single cutoff, incident torus histories split into the regular
lift base and the rows indexed by their first large endpoint. This split
preserves the original scalar coefficient for arbitrary labelled words. -/
theorem physicalTorusUVSiteLogOrder_readout_eq_regular_and_exceptionalCutoff
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (j : Fin 2) (k : ℕ) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let I := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
    let row := physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e (k := k+1)
    coefficientRgSourceTaylorReadout
        (fun X => physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X j (k+1)) e =
      (∑' a : VacuumRegularAllocatedHistory D T (k := k+1) e, row a.outer a.1) +
      (∑ i : I, ∑ owner : Fin (m+1) → Fin (k+1),
        if VacuumTorusAllocationIncident e owner i.1 ∧ ¬ VacuumRegularInputs D i.1
        then ∑' _mark : VacuumFirstExceptionalEndpoint D i.1, row i owner else 0) := by
  intro C I row
  rw [physicalTorusUVSiteLogOrder_readout_eq_allocatedCutoffRows D β ξ hT G S O cut r out e j k,
    ← physicalVacuumAllocatedCutoffRows_regular_eq_tsum D β ξ hT cut G.twist C e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro owner _
  by_cases hi : VacuumTorusAllocationIncident e owner i.1
  · by_cases hr : VacuumRegularInputs D i.1
    · rw [ite_eq_left ⟨hi, hr⟩, ite_eq_right (fun h => h.2 hr), add_zero]
    · obtain ⟨⟨mark⟩, hu⟩ := vacuumFirstExceptionalEndpoint_nonempty_unique D i.1 hr
      letI : Unique (VacuumFirstExceptionalEndpoint D i.1) :=
        ⟨⟨mark⟩, fun _ => hu.elim _ _⟩
      letI : Fintype (VacuumFirstExceptionalEndpoint D i.1) := Fintype.ofSubsingleton mark
      rw [ite_eq_right (fun h => hr h.2), ite_eq_left ⟨hi, hr⟩, zero_add,
        tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  · have hz := physicalVacuumAllocatedAmplitudes_eq_zero_of_not_incident D β ξ hT cut G.twist e owner i.1 hi
    dsimp only at hz
    rw [ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1), add_zero]
    simp only [physicalVacuumAllocatedCutoffRow, hz, mul_zero]

end TiltedIsing.Impl.RG.Packet3
