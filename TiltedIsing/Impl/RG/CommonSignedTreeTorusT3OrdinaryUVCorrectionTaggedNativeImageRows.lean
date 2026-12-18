-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedImageReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeImageRows

/-! # Tagged weights on the native torus history and image addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
  {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
  (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
  (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
  (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
  (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
  {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)

/-- One original child-word history and image tuple. The tag acts on the
covariance used by the selected lines and residual integral together. It
also dresses every ordered outgoing receiver. -/
@[expose] noncomputable def UVQuotientCutoff.taggedNativeImageRow
    (v : QuotientWord T) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1)
    (a : Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress images) (z : ℂ) : ℂ :=
  let p := uvEmittingLabel h.val
  let l i := v.2 (Fin.cast h.property.2.2 i)
  ((v.1.factorial : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist
    (uvTaggedSiteCovariance G S O cut r out z) (Fin.elim0 : Fin 0 → E) h.val Fin.elim0) *
    ((∏ i, uvTaggedReceivingCoefficient G S O z (p i).2 (out (a i).1).1 (l i).1.1 (l i).2) *
      (∏ i, physicalT3OuterSiteLine cut G.twist r (p i).2
        (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (a i).1).1) (a i).2.val))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
