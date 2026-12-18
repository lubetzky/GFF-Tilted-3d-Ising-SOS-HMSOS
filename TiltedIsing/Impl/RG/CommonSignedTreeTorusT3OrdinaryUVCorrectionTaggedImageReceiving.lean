-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedImageTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongReceiving
import Mathlib.Tactic

/-! # Ordered site readback of the tagged UV receiving columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The tagged image column sampled at the original ordered receiving label
and site. The compensator reciprocal acts before sampling. -/
@[expose] noncomputable def uvTaggedReceivingCoefficient {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (z : ℂ) (colour : Fin 2) (q : X[T])
    (α : Fin 4) (x : Q[T]) : ℂ :=
  let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
  let R := physicalTorusFieldDiagonalScaling fun i => (uvTaggedImageDenominator G S O z i)⁻¹
  physicalT3AssignedSiteReadout G (P (R (physicalT3OuterProjectedSite G O colour q))) α x

/-- Setting the compensator tag to one recovers the native receiving coefficient. -/
theorem uvTaggedReceivingCoefficient_one {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (colour : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) :
    uvTaggedReceivingCoefficient G S O 1 colour q α x =
      physicalT3UVReceivingCoefficient G S O 0 colour q α x := by
  simp only [uvTaggedReceivingCoefficient, physicalT3UVReceivingCoefficient,
    uvTaggedImageDenominator, physicalTorusUVJetFactor, one_mul, ite_true, LinearMap.comp_apply]

private theorem assignedSiteReadout_smul {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (v : GeneratorSpace G.modes) (c : ℂ) (α : Fin 4) (x : Q[T]) :
    physicalT3AssignedSiteReadout G (c • v) α x = c * physicalT3AssignedSiteReadout G v α x := by
  unfold physicalT3AssignedSiteReadout
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [mul_assoc]

/-- The tagged ordered receiving test at every native site and image. Incompatible
colours vanish before any sum, while the compatible image carries its own signed line. -/
theorem uvTaggedImageEntry_siteReadout_eq_receiving {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (z : ℂ)
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    (p : Fin (Fintype.card X[T]) × Fin 2) (a : UVOutgoingImageAddress images)
    (α : Fin 4) (x : Q[T]) :
    let q := out a.1
    physicalT3AssignedSiteReadout G (fun k => uvTaggedImageEntry G S O cut r out z o p k a) α x =
      if q.2 = decide (p.2 = 0) then
        physicalT3OuterSiteLine (T := T) cut G.twist r p.2 (o (rgBerezinCoordinateIndex T p.1))
          (o q.1) a.2.val * uvTaggedReceivingCoefficient G S O z p.2 q.1 α x
      else 0 := by
  intro q
  let A := movingNativeChart O
  let M := (G.projection (physicalNativeShellChart A) 0).comp
    (physicalTorusFieldDiagonalScaling fun i => (uvTaggedImageDenominator G S O z i)⁻¹)
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let c := physicalTorusOuterOutgoingImage (T := T) cut G.twist r p.2
    (o (rgBerezinCoordinateIndex T p.1)) (o q.1, q.2) a.2.val
  change physicalT3AssignedSiteReadout G
    (c • uvTaggedImageTransport G S O cut r out z (Pi.single a.1 1)) α x = _
  rw [assignedSiteReadout_smul]
  by_cases hcol : q.2 = decide (p.2 = 0)
  · rw [ite_eq_left hcol]
    have he : uvTaggedImageTransport G S O cut r out z (Pi.single a.1 1) =
        physicalT3OuterOutgoingSiteUnit T G.twist rB rW q.2 •
          M (physicalT3OuterProjectedSite G O p.2 q.1) := by
      change M (G.projection O 0 (firstBulkDualGeneratorMap G.modes
        (lastModeSpatialGridMap G.twist rB rW out G.grid A.shell.p (Pi.single a.1 1)))) = _
      rw [physicalT3_outerOutgoing_basis_eq_siteGenerator G A rB rW out a.1]
      change M (G.projection O 0 (physicalT3OuterOutgoingSiteUnit T G.twist rB rW q.2 •
        ∑ w : Fin 2, physicalT3SiteGenerator G A
          ((if q.2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T q.1))) = _
      simp only [map_smul, physicalT3OuterProjectedSite, hcol, decide_eq_true_eq, A]
    rw [he, assignedSiteReadout_smul]
    change c * (physicalT3OuterOutgoingSiteUnit T G.twist rB rW q.2 *
      uvTaggedReceivingCoefficient G S O z p.2 q.1 α x) = _
    unfold c physicalT3OuterSiteLine
    rw [hcol]
    ring
  · rw [ite_eq_right hcol]
    have hc : c = 0 := by
      by_cases hp : p.2 = 0
      · have hq : q.2 = false := by simpa [hp] using hcol
        simp [c, hp, hq, physicalTorusOuterOutgoingImage]
      · have hq : q.2 = true := by simpa [hp] using hcol
        simp [c, hp, hq, physicalTorusOuterOutgoingImage]
    rw [hc, zero_mul]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
