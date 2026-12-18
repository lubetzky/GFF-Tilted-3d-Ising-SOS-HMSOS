-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarWindowSupport

/-! # Readback of all three stages on the embedded lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The cylindrical states determine at most one finite planar history
-- with all expanded masks on the embedded sheet.
theorem auxiliaryLiftFirst_planarHistory_eq_of_periodized_expanded
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H K : InterfaceFinitePlanarHistory φ)
    (hH : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root)
    (hK : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent K C) ⊆
      P.liftComponent root)
    (hT : auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate =
      auxiliaryLiftFirstPeriodizeStage G ρ φ.spin K.lower.intermediate)
    (hF : auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState =
      auxiliaryLiftFirstPeriodizeStage G ρ φ.spin K.lower.finalState)
    (hI : auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨H.interface.val, H.interface_relative_finite⟩ =
      auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨K.interface.val, K.interface_relative_finite⟩) : H = K :=
  auxiliaryLiftFirst_planarHistory_eq_of_periodizedStages P root ht H K
    (auxiliaryLiftFirst_planarHistory_changes_in_expanded H hH)
    (auxiliaryLiftFirst_planarHistory_changes_in_expanded K hK) hT hF hI

end
end TiltedIsing.Impl.RG
