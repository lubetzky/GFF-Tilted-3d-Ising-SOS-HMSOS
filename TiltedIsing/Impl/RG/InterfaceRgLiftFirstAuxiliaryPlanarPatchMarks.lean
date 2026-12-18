-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarGas
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

/-! # Reference-mark readout on a fixed physical planar patch -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

/-- A planar label contained in an aligned patch has exactly the same
physical reference sites in both continuations. -/
theorem auxiliaryLiftFirst_planarReferenceMarkSites_eq_of_patch_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (φ ψ : PlanarFootprintReference)
    (T : Finset (HexVertex × HexVertex)) (x : AuxiliaryLiftFirstPlanarWindowLabel U T)
    (h : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c) :
    auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin x.val =
      auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin x.val := by
  ext p
  simp only [auxiliaryLiftFirstPlanarReferenceMarkSites, Finset.mem_filter]
  apply and_congr_right
  intro hp
  let q := U.family.planarPlaquetteEquiv p
  have hq : IsWBond (triangleSupport T : Set HexVertex) q :=
    fun v hv => x.property ⟨p, hp, hv⟩
  obtain ⟨hl, hr⟩ := meetsW_of_face hq
  change (φ.spin q.1 ≠ φ.spin (q.1 + TiltedIsing.unitVec q.2)) ↔
    (ψ.spin q.1 ≠ ψ.spin (q.1 + TiltedIsing.unitVec q.2))
  rw [h _ hl, h _ hr]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- The two planar references physically agree on the cube lines through
-- the common tile patch. The correspondence on actual reference marks
-- keeps each label and site, the exact tile footprint, and its weight.
theorem auxiliaryLiftFirst_planarReferenceMarkEquiv_of_patch_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (φ ψ : PlanarFootprintReference)
    (T : Finset (HexVertex × HexVertex))
    (h : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c) :
    ∃ e : AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T ≃
        AuxiliaryLiftFirstPlanarWindowReferenceMark U ψ T,
      ∀ m, (e m).1 = m.1 ∧ (e m).2.val = m.2.val ∧
        auxiliaryLiftFirstPlanarMarkFootprint U ψ T (.inl (e m)) =
          auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inl m) ∧
        ∀ t, (auxiliaryLiftFirstPlanarWindowGas U ψ T t).mw (.inl (e m)) PUnit.unit =
          (auxiliaryLiftFirstPlanarWindowGas U φ T t).mw (.inl m) PUnit.unit := by
  have hs := fun x => auxiliaryLiftFirst_planarReferenceMarkSites_eq_of_patch_agreement U φ ψ T x h
  let E (x : AuxiliaryLiftFirstPlanarWindowLabel U T) :
      ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin x.val) ≃
        ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin x.val) :=
    Equiv.subtypeEquivRight (fun p => by rw [hs x])
  refine ⟨Equiv.sigmaCongrRight E, fun m => ⟨rfl, rfl, rfl, fun t => ?_⟩⟩
  change contactActivity U.family t none m.1.val /
      ((auxiliaryLiftFirstPlanarReferenceMarkSites U ψ.spin m.1.val).card : ℝ) =
    contactActivity U.family t none m.1.val /
      ((auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin m.1.val).card : ℝ)
  rw [hs m.1]

end
end TiltedIsing.Impl.RG
