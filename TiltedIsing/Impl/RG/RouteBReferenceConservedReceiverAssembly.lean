-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.RouteBReferenceConservedPlaneReceiver
public import TiltedIsing.Impl.RG.RouteBReferenceDegreeAllocatedConserved
import TiltedIsing.Impl.RG.RouteBReferencePlaneCarryFibre
import TiltedIsing.Impl.RG.RouteBReferencePlaneGuardedDegreeFibre

/-! # The conserved raw receiver after summing carry and contracted degrees -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The carry and all contracted degree fibres reproduce the raw conserved
plane receiver with the lattice physical and source-factorial normalization. -/
theorem routeB_conservedPlaneReceiver_eq_carry_add_datumSeries
    (A : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {f m : ℕ} (hf : 0 < f) (he : Even f) (a : Slots f m) (B V : SelectedPlaneWords)
    (col : Fin m → Fin 3) (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) :
    let D := physicalNativeShellChart A
    let μ : Slots f m → Plane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    let I := Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β
    let U : SelectedPlaneWords := fun t k β c =>
      ∑ π : Equiv.Perm (Fin t), ((π.sign : ℂ) / (t.factorial : ℂ)) •
        (B t k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    let norm := (packet7C3SeedPhysicalFactor D f : ℂ) / (m.factorial : ℂ)
    ‖nativeStepRatio D g j‖ ≤ 1/2 → (∑ k, μ k) = 0 →
    (∀ n t (legs : ReceiverLegs n) (c : Fin t → Fin 3),
      2 ≤ n → Even n → t ≤ m →
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ legs) → B n t legs c = 0) →
    (∀ β : ReceiverLegs f,
      (∑' d : SelectedPlaneShape (m := m) β,
        (selectedPlaneOccurrenceRow d D g j B col a).variation Set.univ) ≠ ⊤) →
    (∀ (β : ReceiverLegs f) E, MeasurableSet E →
      HasSum (fun d : SelectedPlaneShape (m := m) β =>
        selectedPlaneOccurrenceRow d D g j B col a E) (V f m β col E)) →
    (∀ (d : I) (i : Fin (d.2.r+1)), IsFiniteMeasure (selectedPlaneVertexInput d.2 B col i).variation) →
    (∀ (d : I) (H : histories d.2),
      Integrable (fun y : PlacedBlocks d.2.fields d.2.sources ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d.2 *
          planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d.2) d.2.pick
            (selectedPlaneBlackColour d.2) (selectedPlaneWhiteColour d.2)
            (fun i l => selectedPlaneDirections (d.2.legs i l)) H.1.val H.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d.2) d.2.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput d.2 B col)).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    norm * receiverAction D V col (planeColourOfLabel D ∘ α) μ =
      norm * receiverAction D B col (planeColourOfLabel D ∘ α) μ +
        ∑' k : RouteBContractedDegreeKey, ∑' b : RouteBFixedDegreeDatum k.2.val f,
          routeBConservedAllocatedRead D (nativeStepRatio D g) j U b.val
            (α ∘ finCongr b.property.2.1) (u ∘ finCongr b.property.2.1) η col := by
  classical
  intro D μ I U norm hz hμ hB hMass hSet hFinite hInt
  let read (d : I) :=
    ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
      if Prod.fst ∘ d.1 = (planeColourOfLabel D ∘ α) ∘ π then
        routeB_retainedExteriorRead D g j d.2 B col (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))
      else 0
  let row (k : Option RouteBContractedDegreeKey) :=
    ∑' d : {d : I // routeB_planeOccurrenceDegreeKey d.2 = k}, read d.val
  have hSum : HasSum row (receiverAction D V col (planeColourOfLabel D ∘ α) μ) :=
    routeB_conservedPlaneReceiver_hasSum_degree D g j hz a B V col _ μ hμ hMass hSet hFinite hInt
  let E := Equiv.optionEquivSumPUnit.{0} RouteBContractedDegreeKey
  have hSome : Summable (fun k => row (some k)) :=
    hSum.summable.comp_injective (Option.some_injective _)
  have hSplit : (∑' k, row k) = (∑' k, row (some k)) + row none := by
    rw [← E.symm.tsum_eq row]
    rw [Summable.tsum_sum (f := fun x => row (E.symm x)) hSome Summable.of_finite]
    simp only [E, Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr,
      tsum_fintype, Fintype.sum_unique]
  have hCarry : row none = receiverAction D B col (planeColourOfLabel D ∘ α) μ :=
    routeB_planeCarryFibre_eq_receiver D g j he hf B col _ μ
  rw [← hSum.tsum_eq, hSplit, hCarry, add_comm, mul_add]
  congr 1
  rw [routeB_conservedDatumSeries_eq_plane A g j hz α u η col B hμ, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hDegree := routeB_planeGuardedDegreeFibre_eq_datum D g j hf k α u η B col hB
  change norm * row (some k) = _
  rw [show row (some k) = _ from hDegree]
  have hCoeff : norm * ((k.1+1).factorial : ℂ)⁻¹ =
      (((k.1+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (packet7C3SeedPhysicalFactor D f : ℂ) := by
    unfold norm
    rw [div_eq_mul_inv]
    generalize (packet7C3SeedPhysicalFactor D f : ℂ) = p
    generalize ((k.1+1).factorial : ℂ)⁻¹ = a
    generalize (m.factorial : ℂ)⁻¹ = b
    exact (mul_comm (p * b) a).trans
      ((mul_assoc a p b).symm.trans (mul_right_comm a p b))
  rw [← mul_assoc, hCoeff]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
