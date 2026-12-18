-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOriginalOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRows
import Mathlib.Tactic

/-! # The signed allocated physical vacuum order at either absorbed cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The allocated coefficient of one original physical history at a single
absorbed cutoff. The original Wick signs and both factorials are part
of the coefficient. There is no subtraction in this evaluation. -/
@[expose] noncomputable def physicalVacuumAllocatedCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E)
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 0)
    (owner : Fin m → Fin k) : ℂ :=
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace 0 := 0
  let amp v (A : CoefficientRgFiniteSource E) := physicalTorusOuterAmplitude D β ξ hT cut y
    (torusFirstStepProjectSources T E A) (i.1 v)
  (m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label)
      (L ∘ physicalTorusOuterWordVector ∘ label) ∅ i.2 *
    ∏ v, sourceDirectionalDerivative (sourceAllocatedDirections owner (fun j => Pi.single (e j) 1) v)
      (amp v) 0

/-- The sum of distinguished changes within an original allocation is the
difference of that allocation's independently evaluated two contractions.
This algebraic step preserves the complete colour and contraction history. -/
theorem physicalVacuumAllocatedChange_sum_eq_cutoffSub
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Fin 2 → Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E)
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 0)
    (owner : Fin m → Fin k) :
    (∑ c, physicalVacuumAllocatedChange D β ξ hT cut y C e i owner c) =
      physicalVacuumAllocatedCutoffRow D β ξ hT cut y (C 1) e i owner -
        physicalVacuumAllocatedCutoffRow D β ξ hT cut y (C 0) e i owner := by
  simp only [physicalVacuumAllocatedChange, physicalVacuumAllocatedCutoffRow]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← physicalVacuumChangedContraction_sum (C 1) (C 0) i,
    mul_sub, sub_mul]

/-- The repeated or higher source readout of the actual order is the
difference of the two independent sums over original incident allocations.
The same finite set and source allocation are used at each cutoff. -/
theorem physicalTorusNativeVacuumOrder_readout_eq_cutoffRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E) (k : ℕ) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out
    let sum (j : Fin 2) :=
      ∑ i : PhysicalTorusOuterHistory J (k+1) 0, ∑ owner : Fin m → Fin (k+1),
        physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist (C j) e i owner
    coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 0 (k+1)) e =
      sum 1 - sum 0 := by
  intro J C sum
  have h : coefficientRgSourceTaylorReadout (fun X =>
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 0 (k+1)) e =
      ∑ i : PhysicalTorusOuterHistory J (k+1) 0, ∑ owner, ∑ c,
        physicalVacuumAllocatedChange D β ξ hT cut G.twist C e i owner c :=
    physicalTorusNativeVacuumOrder_readout_eq_allocatedChanges D β ξ hT G S O cut r out e k
  rw [h]
  unfold sum
  simp_rw [physicalVacuumAllocatedChange_sum_eq_cutoffSub, Finset.sum_sub_distrib]

end TiltedIsing.Impl.RG.Packet3

