-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarSlotCarrier
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarOwnerFaces

/-! # Retained owner masks on the actual embedded planar history -/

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

private theorem retainedMask_of_readout {W : Set HexVertex} {ψ : Cube → Bool}
    {A B : Set OrientedReferenceFace} (h : AuxiliaryLiftFirstPlanarFaceReadout G W A B)
    (hψ : ∀ c, MeetsW W c → ψ c = ρ c) :
    cylOrientedFace G '' (A ∩ orientedReferenceFaces ψ) =
      cylOrientedFace G '' B ∩ (cylOrientedFace G '' orientedReferenceFaces ρ) := by
  rw [← h.1, liftFirst_cylFace_image_inter_reference (auxiliaryReference_periodic S)]
  congr 1
  ext f
  apply and_congr_right
  intro hf
  have he := liftFirst_orientedFace_mem_iff_of_copy ψ ρ 0
    (fun c hc => by simpa only [add_zero] using (hψ c hc).symm) f (h.2 f hf)
  simpa [orientedFaceShift, interfaceTranslateBond] using he

-- Statement (Definition 3.14 [`def:history-footprint`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The input is an actual cylindrical history carried by the selected
-- embedded sheet. On any agreeing proper continuation, its exact stage
-- history admits a stage-preserving owner bijection; each owner's
-- retained planar mask lies in the sheet and projects to its retained
-- cylindrical mask.
theorem auxiliaryLiftFirst_planarHistory_retainedOwnerMasks
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c) :
    ∃ H : InterfaceFinitePlanarHistory φ, AuxiliaryLiftFirstPlanarHistorySupport X (P.liftComponent root) H ∧
      ∃ e : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstRawOwner X,
        ∀ d, (e d).elim (fun a => a.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2) =
            auxiliaryLiftFirstPlanarOwnerDirection H d ∧
          cylOrientedFace G '' auxiliaryLiftFirstPlanarRetainedOwnerFaces H d =
            auxiliaryLiftFirstRetainedOwnerFaces X (e d) ∧
          ∀ f ∈ auxiliaryLiftFirstPlanarRetainedOwnerFaces H d, IsWBond (P.liftComponent root) f.1 := by
  obtain ⟨H, _, hH, eT, eF, eI, hT, hF, hI⟩ :=
    auxiliaryLiftFirst_planarHistory_ownerFaceReadouts_of_reference_agreement X h₃ P hP hM root ht hW φ hφ
  let e : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstRawOwner X :=
    (eT.sumCongr eF).sumCongr eI
  refine ⟨H, hH, e, ?_⟩
  have outer (d : ↥H.lower.outerDefects) :
      H.lower.outerFootprint d ∩ orientedReferenceFaces φ.spin = H.lower.outerFootprint d :=
    Set.inter_eq_left.mpr (fun _ h => h.1)
  have third (d : ↥H.vertical) :
      H.assignedFootprint (.inr d) ∩ orientedReferenceFaces φ.spin = H.assignedFootprint (.inr d) :=
    Set.inter_eq_left.mpr (fun _ h => h.1)
  rintro ((d | d) | d)
  · refine ⟨rfl, ?_, (hT d).2.2⟩
    change cylOrientedFace G '' H.lower.outerFootprint d =
      (cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint X.history.lower (eT d)) ∩ _
    simpa only [outer d] using retainedMask_of_readout (hT d).2 hφ
  · exact ⟨rfl, retainedMask_of_readout (hF d).2 hφ, fun f hf => (hF d).2.2 f hf.1⟩
  · refine ⟨rfl, ?_, (hI d).2.2.2⟩
    change cylOrientedFace G '' H.assignedFootprint (.inr d) =
      (cylOrientedFace G '' cylLiftFirstInterfaceBaseAssignedFootprint X.history.lower
        X.history.verticalDefects (.inr (eI d))) ∩ _
    simpa only [third d] using retainedMask_of_readout (hI d).2.2 hφ

end
end TiltedIsing.Impl.RG
