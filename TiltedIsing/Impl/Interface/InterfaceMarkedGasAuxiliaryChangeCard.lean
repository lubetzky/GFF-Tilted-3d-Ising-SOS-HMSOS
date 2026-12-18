-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryMobius
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionDeletion

/-! # Finite-window count of changed auxiliary contact plaquettes

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

local notation "S" => U.sectorEquiv s
local notation "P" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

/-- The plaquettes where the full auxiliary history differs from its reference. -/
def auxiliaryHistoryContactChange : Finset (U.family.Plaquette (some s)) :=
  interfacePerturbedContactFaces U s X.history.interface ∆ interfacePerturbedContactFaces U s ref

/-- Forget the occupied-side tag and send a reference face orbit to the contact carrier. -/
def auxiliaryWindowContactFaces (W : Finset (CylOrientedFace P)) :
    Finset (U.family.Plaquette (some s)) :=
  W.image (fun q => (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S q.1))

private theorem auxiliaryContactFaces_mem_bond
    (σ : Cube → Bool) (hσ : CylPeriodic P σ)
    (hf : (auxiliaryInterfacePlaquettes S σ).Finite) (b : Bond) :
    (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S b) ∈
      interfacePerturbedContactFaces U s σ ↔ IsReferencePlaquette σ b := by
  rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s σ hf,
    ← auxiliaryInterfacePlaquettes_mem_projection_iff hσ b]
  simp only [Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

/-- All reference plaquettes removed by the actual history lie in its expanded window. -/
theorem auxiliaryHistory_removed_subset_window
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (W : Finset (CylOrientedFace P)) (hW : X.history.ExpandedFootprintsIn (W : Set _)) :
    interfacePerturbedContactFaces U s ref \
      interfacePerturbedContactFaces U s X.history.interface ⊆ auxiliaryWindowContactFaces U s W := by
  intro p hp
  obtain ⟨hpR, hpX⟩ := Finset.mem_sdiff.mp hp
  let b := InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s p)
  have he : (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S b) = p := by
    rw [interfaceCylinderPlaquetteProjection_liftOne, Equiv.symm_apply_apply]
  have hR := auxiliaryContactFaces_mem_bond U s ref (auxiliaryReference_periodic S)
    (auxiliaryReference_plaquettes_finite S) b
  have hX := auxiliaryContactFaces_mem_bond U s X.history.interface X.history.interfaceAdmissible.1
    (auxiliaryHistory_plaquettes_finite U s X hS) b
  rw [he] at hR hX
  let q : OrientedReferenceFace := (b, ref b.1)
  have hq : q ∈ orientedReferenceFaces ref := ⟨hR.mp hpR, rfl⟩
  have hvq : (plaquetteEdge b.1 b.2).1 ∈ projectedPlaquetteTriangles q.1 := by
    simp [q, projectedPlaquetteTriangles]
  have hchange : ¬ (IsReferencePlaquette
      (cylInterfaceRestrictedInterface X.history (fun _ => True)) b ↔ IsReferencePlaquette ref b) := by
    rw [auxiliaryRestrictedInterface_all X]
    exact fun h => hpX (hX.mpr (h.mpr (hR.mp hpR)))
  obtain ⟨B, _, hqB⟩ := auxiliaryPlaquetteChange_owner X _ b hq hvq hchange
  have hmem : cylOrientedFace P q ∈ W := by
    rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset] at hqB
    exact hW B hqB
  apply Finset.mem_image.mpr
  refine ⟨cylOrientedFace P q, hmem, ?_⟩
  exact he

/-- The number of changed contact plaquettes in an active auxiliary history is bounded by
its excess plus twice the size of the containing reference window. -/
theorem auxiliaryHistoryContactChange_card_le
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (W : Finset (CylOrientedFace P)) (hW : X.history.ExpandedFootprintsIn (W : Set _)) :
    ((auxiliaryHistoryContactChange U s X).card : ℝ) ≤ 2 * W.card + X.history.excess := by
  let I := interfacePerturbedContactFaces U s X.history.interface
  let R := interfacePerturbedContactFaces U s ref
  have harea : (I.card : ℝ) - R.card = X.history.excess := by
    unfold I R CylCompleteHistory.excess
    rw [interfacePerturbedContactFaces_card_eq_cylEnergy U s _
      (auxiliaryHistory_plaquettes_finite U s X hS),
      interfacePerturbedContactFaces_card_eq_cylEnergy U s _
        (auxiliaryReference_plaquettes_finite S)]
  have hcount := (interfacePerturbedDeletion_difference_of_disjoint_changes R R I I
    (auxiliaryWindowContactFaces U s W) X.history.excess (by
      ext p
      simp only [Finset.mem_symmDiff, Finset.mem_union]
      tauto)
    (by simp) (auxiliaryHistory_removed_subset_window U s X hS W hW) harea).2
  have hw : ((auxiliaryWindowContactFaces U s W).card : ℝ) ≤ W.card := by
    exact_mod_cast Finset.card_image_le
  change ((I ∆ R).card : ℝ) ≤ _
  linarith

end
end TiltedIsing.Impl.Interface
