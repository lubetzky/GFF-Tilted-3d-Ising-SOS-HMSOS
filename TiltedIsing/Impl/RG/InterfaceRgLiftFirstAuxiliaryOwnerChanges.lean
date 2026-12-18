-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryOwnerCopy
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Changed cubes of actual copied owners -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- On the anchored lift, corresponding defects change exactly the same spins
relative to their respective stage references. -/
def AuxiliaryLiftFirstChangedOwnerCopy {L : Type} [AddCommGroup L]
    {G G' : L →+ Cube} {i : Fin 3} {ρ ρ' : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} {F' : Finset (CylAxisDefect G' i ρ')}
    (W : Set HexVertex) (t : Cube) (e : ↥F ≃ ↥F') : Prop :=
  ∀ (d : ↥F) c, IsWCube W c →
    (d.val.configuration c ≠ ρ c ↔ (e d).val.configuration (c + t) ≠ ρ' (c + t))

private theorem ownerChange_iff_patchChange_and_support {L : Type} [AddCommGroup L]
    {G : L →+ Cube} {i : Fin 3} {ρ σ : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)}
    (hF : CylAxisDefectFamilySeparated F) (hσ : σ = combineCylAxisDefectFamily G i ρ F hF)
    (d : ↥F) (c : Cube) :
    d.val.configuration c ≠ ρ c ↔
      σ c ≠ ρ c ∧ axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support := by
  constructor
  · intro hc
    refine ⟨?_, d.val.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hc⟩
    rw [hσ]
    exact cyl_patch_changed_spin_of_member F hF d.val d.property c hc
  · rintro ⟨hc, hs⟩
    rwa [hσ, combineCylAxisDefectFamily_eq_on_support F hF d.val d.property c hs] at hc

private theorem changedOwnerCopy_of_supportMatch {L : Type} [AddCommGroup L]
    {G G' : L →+ Cube} (i : Fin 3) {ρ ρ' σ σ' : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} {F' : Finset (CylAxisDefect G' i ρ')}
    (hF : CylAxisDefectFamilySeparated F) (hF' : CylAxisDefectFamilySeparated F')
    (hσ : σ = combineCylAxisDefectFamily G i ρ F hF)
    (hσ' : σ' = combineCylAxisDefectFamily G' i ρ' F' hF')
    {W : Set HexVertex} {A B : Cube} (hA : diagProj A = 0)
    (copy : ∀ c, MeetsW W c → σ' (c - B) = σ (c - A))
    (refCopy : ∀ c, MeetsW W c → ρ' (c - B) = ρ (c - A))
    (owners : AuxiliaryOwnerSupportMatch i F F' σ W A B) :
    ∃ e : ↥F ≃ ↥F', AuxiliaryLiftFirstChangedOwnerCopy W (A - B) e := by
  obtain ⟨e, he⟩ := owners
  refine ⟨e, fun d c hc => ?_⟩
  have hw : IsWCube W (c + A) := fun j => by rw [hexTri_vertical _ _ hA]; exact hc j
  have hs := copy (c + A) ⟨0, hw 0⟩
  have hr := refCopy (c + A) ⟨0, hw 0⟩
  rw [add_sub_cancel_right, add_sub_assoc] at hs hr
  refine (ownerChange_iff_patchChange_and_support hF hσ d c).trans
    (Iff.trans ?_ (ownerChange_iff_patchChange_and_support hF' hσ' (e d) (c + (A - B))).symm)
  rw [hs, hr]
  apply and_congr_right
  intro hn
  have hh := he d (c + A) hw (by rwa [add_sub_cancel_right])
  rwa [add_sub_cancel_right, add_sub_assoc] at hh

/-- One common changed cube per owner identifies the geometric owner bijection
with the spin-copy bijection, by separation of destination supports. -/
theorem liftFirst_changedOwnerCopy_of_representatives {L : Type} [AddCommGroup L]
    {G G' : L →+ Cube} {i : Fin 3} {ρ ρ' : Cube → Bool}
    {F : Finset (CylAxisDefect G i ρ)} {F' : Finset (CylAxisDefect G' i ρ')}
    (hF' : CylAxisDefectFamilySeparated F')
    {W : Set HexVertex} {t : Cube} (e : ↥F ≃ ↥F') {e' : ↥F ≃ ↥F'}
    (copy : AuxiliaryLiftFirstChangedOwnerCopy W t e')
    (place : ∀ d : ↥F, ∃ c, IsWCube W c ∧ d.val.configuration c ≠ ρ c ∧
      axisPlanePoint i (c + t) ∈ cylAxisSupportLift G' i (e d).val.support) :
    AuxiliaryLiftFirstChangedOwnerCopy W t e := by
  suffices he : e = e' from he.symm ▸ copy
  apply Equiv.ext
  intro d
  obtain ⟨c, hc, hd, hcd⟩ := place d
  have hs := (e' d).val.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ (c + t) ((copy d c hc).mp hd)
  apply Subtype.ext
  by_contra hn
  exact hF' _ (e d).property _ (e' d).property hn _ hcd _ hs (Or.inl rfl)

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂

/-- The actual source and destination owners in all three sorting stages
change the same cubes on the common lift (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_ownerChanges
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    let H := X.history.lower
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      (∃ e₀ : CylHistoryOuterDefect H ≃ CylHistoryOuterDefect Y.history.lower,
        AuxiliaryLiftFirstChangedOwnerCopy W (A - B) e₀) ∧
      (∃ e₁ : CylHistoryInnerDefect H ≃ CylHistoryInnerDefect Y.history.lower,
        AuxiliaryLiftFirstChangedOwnerCopy W (A - B) e₁) ∧
      (∃ e₂ : ↥X.history.verticalDefects ≃ ↥Y.history.verticalDefects,
        AuxiliaryLiftFirstChangedOwnerCopy W (A - B) e₂) := by
  intro S' a b A B W H
  obtain ⟨Y, hcopy, hH, hJ, hI, ho, hi, hv⟩ :=
    auxiliaryLiftFirst_historyCopy_with_owners X P hP root hM hW N hN h₃M h₃N height
  let H' := Y.history.lower
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have refCopy (c : Cube) (hc : MeetsW W c) :
      auxiliaryReference S' (c - B) = auxiliaryReference S (c - A) :=
    (auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height c hc).symm
  exact ⟨Y, hH, hJ, hI,
    changedOwnerCopy_of_supportMatch 0 H.outerSeparated H'.outerSeparated
      H.intermediateIsPatch H'.intermediateIsPatch hA (fun c hc => (hcopy c hc).1) refCopy ho,
    changedOwnerCopy_of_supportMatch 1 H.innerSeparated H'.innerSeparated
      H.finalIsPatch H'.finalIsPatch hA (fun c hc => (hcopy c hc).2.1) (fun c hc => (hcopy c hc).1) hi,
    changedOwnerCopy_of_supportMatch 2 X.history.verticalSeparated Y.history.verticalSeparated
      X.history.interfaceIsPatch Y.history.interfaceIsPatch hA
      (fun c hc => (hcopy c hc).2.2) (fun c hc => (hcopy c hc).2.1) hv⟩

end TiltedIsing.Impl.RG
