-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOmittedPlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularOrderIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumMarkedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusNativeBulkVacuumTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumReserve
import TiltedIsing.Impl.RG.GeneralFamilyCompactFirstStep
import TiltedIsing.Impl.RG.GeneralFamilyCompactMovingSignedStep

/-! # The signed planar vacuum at the two absorbed cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

/-- Regular bare planar histories of order `k+1`, with their allocation,
quotient projection, compatible contraction history and complete lift. -/
abbrev VacuumRegularPlanarCutoffHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) (k : ℕ) :=
  Σ a : VacuumRegularAllocatedHistory D T (k := k+1) e,
    {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a.1 // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e a.1 u = a.2.1}

/-- Omitted bare planar histories of order `k+1`. The first large endpoint
and the full planar contraction history remain on the index. -/
abbrev VacuumOmittedPlanarCutoffHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (e : Fin 2 → CoefficientRgEdge) (k : ℕ) :=
  Σ owner : Fin 2 → Fin (k+1), VacuumOmittedPlanarHistory D (T := T) e owner

/-- The independent regular and omitted bare planar contractions, with
the connected and source factorials in each row. Both source slots are
labelled even when they designate the same edge. -/
@[expose] noncomputable def physicalVacuumPlanarCutoffOrder
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) (j : Fin 2) (k : ℕ) : ℂ :=
  (∑' u : VacuumRegularPlanarCutoffHistory D hT e k,
    physicalVacuumPlanarCutoffRow D β ξ hT cut S O e u.1.1 u.1.2.1 u.1.2.2 u.2 j) +
  (∑' u : VacuumOmittedPlanarCutoffHistory D T (Subtype.val ∘ e) k,
    physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
      u.1 u.2.1 u.2.2.1 j)

/- The compiled signed planar identification is exported by
`physicalVacuumPlanarCutoff_hasSum_corrected` and
`physicalVacuumPlanarCutoff_hasSum_corrected_of_memberCaps`. -/

end TiltedIsing.Impl.RG.Packet3

