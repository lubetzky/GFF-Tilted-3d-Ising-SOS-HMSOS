-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumProjection

/-! # Exterior evaluation of finite prepared quotient coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Exterior evaluation of the independent quotient vertex in raw
kernel normalization. It uses the exact outgoing-site window. -/
@[expose] noncomputable def QuotientProductionCutoff.outgoingPolynomial {T : RGTorusShape}
    (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ) (w : SourceWord) : Algebra G.modes :=
  (F.degree.factorial : ℂ)⁻¹ •
    ∑ u ∈ F.outgoing, F.coefficient g K w u •
      ExteriorAlgebra.ιMulti ℂ F.degree (physicalT3SiteGenerator G A ∘ u)

/-- Exterior evaluation of the raw quotient coefficient at any receiving
window, keeping the physical site substitution inside that window. -/
theorem QuotientProductionCutoff.preparedCoefficient_exterior_eq_receivingSum
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ) (w : SourceWord) :
    let B (u : Fin F.degree → JetLeg × Q[T]) := ExteriorAlgebra.ιMulti ℂ F.degree
      (physicalT3SiteGenerator G A ∘ u)
    (F.degree.factorial : ℂ)⁻¹ •
      (∑ v, F.preparedCoefficient G A k z g K w ⟨_, v⟩ • B v) =
    (F.degree.factorial : ℂ)⁻¹ •
      ∑ u ∈ F.outgoing, ∑ y ∈ F.receiving,
        (F.coefficient g K w u * ∏ i, physicalT3PreparedSiteSlot G A k z (u i) (y i)) •
          B (physicalT3PreparedReceivingWord u y) := by
  classical
  intro B
  apply congrArg (fun Z : Algebra G.modes => (F.degree.factorial : ℂ)⁻¹ • Z)
  simp only [preparedCoefficient, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let l := physicalT3PreparedReceivingWord u y
  let b := ∏ i, physicalT3PreparedSiteSlot G A k z (u i) (y i)
  have hw (v : Fin F.degree → JetLeg × Q[T]) :
      F.receivingWeight G A k z u y ⟨_, v⟩ = if l = v then b else 0 := by
    simp [receivingWeight, l, b]
  simp_rw [hw]
  rw [Finset.sum_eq_single l]
  · simp [l, b, mul_comm]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- With complete receiving sites, the prepared raw quotient words
evaluate to the centered and projected polynomial in the new field
units. The receiving-site substitution precedes exterior collection. -/
theorem QuotientProductionCutoff.preparedCoefficient_exterior_eq_of_completeReceiving
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ) (w : SourceWord)
    (hF : F.receiving = Finset.univ) :
    let U := F.outgoingPolynomial G A g K w
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
    let S := ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z)
    (F.degree.factorial : ℂ)⁻¹ •
      (∑ v : Fin F.degree → JetLeg × Q[T], F.preparedCoefficient G A k z g K w ⟨_, v⟩ •
        ExteriorAlgebra.ιMulti ℂ F.degree (physicalT3SiteGenerator G A ∘ v)) =
      S (P (U - grassmannScalarPart G.modes U • 1)) := by
  classical
  intro U P S
  let B (u : Fin F.degree → JetLeg × Q[T]) :=
    ExteriorAlgebra.ιMulti ℂ F.degree (physicalT3SiteGenerator G A ∘ u)
  have hDegree : 0 < F.degree :=
    (by decide : 0 < 2).trans_le F.datum.nonconstant
  have hU : grassmannScalarPart G.modes U = 0 := by
    simp only [U, outgoingPolynomial, map_smul, map_sum,
      vacuumPlanarSpatial_scalarPart_wedge_eq_zero hDegree, smul_zero,
      Finset.sum_const_zero]
  rw [hU, zero_smul, sub_zero, preparedCoefficient_exterior_eq_receivingSum, hF]
  simp only [U, outgoingPolynomial, map_sum, map_smul]
  apply congrArg (fun Z : Algebra G.modes => (F.degree.factorial : ℂ)⁻¹ • Z)
  apply Finset.sum_congr rfl
  intro u _
  have hu := physicalT3PrepareSiteWord_eq_receivingSum G A k z u
  change S (P (B u)) = ∑ y : Fin F.degree → Q[T],
    (∏ i, physicalT3PreparedSiteSlot G A k z (u i) (y i)) •
      B (physicalT3PreparedReceivingWord u y) at hu
  change _ = F.coefficient g K w u • S (P (B u))
  rw [hu, Finset.smul_sum]
  simp only [smul_smul, B]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

