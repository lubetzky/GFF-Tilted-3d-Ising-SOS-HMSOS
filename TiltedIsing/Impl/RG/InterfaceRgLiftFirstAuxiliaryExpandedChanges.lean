-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBaseMasks
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedOwners
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Changed cubes of corresponding isolated base components -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- The expanded footprint closes the projections of the base footprint and
of every cube changed by the isolated component (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem auxiliaryLiftFirstExpandedFootprint_eq {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (C : AuxiliaryLiftFirstBaseComponent X) :
    cylLiftFirstInterfaceExpandedFootprint X.history C =
      interfaceReferenceTilingClosure (auxiliaryReference S)
        (projectedFootprintTriangleSupport
          (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1 ∪
          projectCubeSet {c | auxiliaryLiftFirstRestrictedStageChange X C c}) := by
  unfold cylLiftFirstInterfaceExpandedFootprint interfaceExpandedFootprintFromData
  dsimp only
  congr 1
  ext v
  constructor
  · rintro (((hv | ⟨c, hc, hv⟩) | ⟨c, hc, hv⟩) | ⟨c, hc, hv⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨c, Or.inl hc, hv⟩
    · exact Or.inr ⟨c, Or.inr (Or.inl hc), hv⟩
    · exact Or.inr ⟨c, Or.inr (Or.inr hc), hv⟩
  · rintro (hv | ⟨c, (hc | hc | hc), hv⟩)
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact Or.inl (Or.inl (Or.inr ⟨c, hc, hv⟩))
    · exact Or.inl (Or.inr ⟨c, hc, hv⟩)
    · exact Or.inr ⟨c, hc, hv⟩

private theorem spin_eq_of_change_iff {x y v w : Bool} (h : v = w)
    (change : x ≠ v ↔ y ≠ w) : x = y := by
  subst w
  cases x <;> cases y <;> cases v <;> simp_all

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂

/-- Arbitrary subsets of the copied base components give the same restricted
stage spins on the common lift. The base masks and the change sets of isolated
components use that same bijection (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_expandedChanges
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
    let G := auxiliaryPeriodMap S
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let t := A - B
    let W := P.liftComponent root
    let H := X.history.lower
    let F := X.history.verticalDefects
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ eBase : cylLiftFirstInterfaceBaseOverlapGraph H F ≃g
          cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects,
        (∀ C, AuxiliaryLiftFirstRootedFaceCopy G G' W t
          (cylOrientedFace G '' (cylLiftFirstInterfaceBaseFootprintComponents H F C).1)
          (cylOrientedFace G' '' (cylLiftFirstInterfaceBaseFootprintComponents Y.history.lower
            Y.history.verticalDefects (eBase.connectedComponentEquiv C)).1)) ∧
        (∀ (keep : AuxiliaryLiftFirstBaseComponent X → Prop) c, IsWCube W c →
          let keep' := fun C' => keep (eBase.connectedComponentEquiv.symm C')
          let H' := Y.history.lower
          let F' := Y.history.verticalDefects
          cylLiftFirstInterfaceRestrictedIntermediate H F keep c =
            cylLiftFirstInterfaceRestrictedIntermediate H' F' keep' (c + t) ∧
          cylLiftFirstInterfaceRestrictedOutput H F keep c =
            cylLiftFirstInterfaceRestrictedOutput H' F' keep' (c + t) ∧
          cylLiftFirstInterfaceRestrictedInterface X.history keep c =
            cylLiftFirstInterfaceRestrictedInterface Y.history keep' (c + t)) ∧
        (∀ C c, IsWCube W c → (auxiliaryLiftFirstRestrictedStageChange X C c ↔
          auxiliaryLiftFirstRestrictedStageChange Y (eBase.connectedComponentEquiv C) (c + t))) := by
  intro S' G G' a b A B t W H F
  obtain ⟨Y, hH, hJ, hI, e₀, e₁, eLower, e₂, eBase, h₀, h₁, h₂, hLower, hBase, masks⟩ :=
    auxiliaryLiftFirst_historyCopy_baseMasks X P hP root hM hW N hN h₃M h₃N height
  let E : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner Y :=
    Equiv.sumCongr (Equiv.sumCongr e₀ e₁) e₂
  have owner (d : AuxiliaryLiftFirstRawOwner X) :
      eBase.connectedComponentEquiv (auxiliaryLiftFirstOwnerBaseComponent X d) =
        auxiliaryLiftFirstOwnerBaseComponent Y (E d) := by
    rcases d with (d | d) | d
    · change (cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects).connectedComponentMk
        (eBase (.inl ((cylLiftFirstHistoryOverlapGraph H).connectedComponentMk (.inl d)))) = _
      rw [hBase]
      change (cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects).connectedComponentMk
        (.inl ((cylLiftFirstHistoryOverlapGraph Y.history.lower).connectedComponentMk (eLower (.inl d)))) = _
      rw [hLower]
      rfl
    · change (cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects).connectedComponentMk
        (eBase (.inl ((cylLiftFirstHistoryOverlapGraph H).connectedComponentMk (.inr d)))) = _
      rw [hBase]
      change (cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects).connectedComponentMk
        (.inl ((cylLiftFirstHistoryOverlapGraph Y.history.lower).connectedComponentMk (eLower (.inr d)))) = _
      rw [hLower]
      rfl
    · change (cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects).connectedComponentMk
        (eBase (.inr d)) = _
      rw [hBase]
      rfl
  have ref (c : Cube) (hc : IsWCube W c) : auxiliaryReference S c = auxiliaryReference S' (c + t) := by
    have hA : diagProj A = 0 := by simp [A, a, diagProj]
    have hm : MeetsW W (c + A) := ⟨0, by rw [hexTri_vertical _ _ hA]; exact hc 0⟩
    have hx := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hm
    change auxiliaryReference S (c + A - A) = auxiliaryReference S' (c + A - B) at hx
    rwa [add_sub_cancel_right, add_sub_assoc] at hx
  have trace (keep : AuxiliaryLiftFirstBaseComponent X → Prop) (c : Cube) (hc : IsWCube W c) :
      let keep' := fun C' => keep (eBase.connectedComponentEquiv.symm C')
      let H' := Y.history.lower
      let F' := Y.history.verticalDefects
      cylLiftFirstInterfaceRestrictedIntermediate H F keep c =
        cylLiftFirstInterfaceRestrictedIntermediate H' F' keep' (c + t) ∧
      cylLiftFirstInterfaceRestrictedOutput H F keep c =
        cylLiftFirstInterfaceRestrictedOutput H' F' keep' (c + t) ∧
      cylLiftFirstInterfaceRestrictedInterface X.history keep c =
        cylLiftFirstInterfaceRestrictedInterface Y.history keep' (c + t) := by
    intro keep' H' F'
    have component (d : AuxiliaryLiftFirstRawOwner X) :
        keep (auxiliaryLiftFirstOwnerBaseComponent X d) ↔
          keep' (auxiliaryLiftFirstOwnerBaseComponent Y (E d)) := by
      change _ ↔ keep (eBase.connectedComponentEquiv.symm (auxiliaryLiftFirstOwnerBaseComponent Y (E d)))
      rw [← owner, Equiv.symm_apply_apply]
    have eq₀ : (∃ d : CylHistoryOuterDefect H,
        keep (auxiliaryLiftFirstOwnerBaseComponent X (.inl (.inl d))) ∧
          d.val.configuration c ≠ auxiliaryReference S c) ↔
        ∃ d : CylHistoryOuterDefect H',
          keep' (auxiliaryLiftFirstOwnerBaseComponent Y (.inl (.inl d))) ∧
            d.val.configuration (c + t) ≠ auxiliaryReference S' (c + t) :=
      e₀.exists_congr fun d => and_congr (component (.inl (.inl d))) (h₀ d c hc)
    have eq₁ : (∃ d : CylHistoryInnerDefect H,
        keep (auxiliaryLiftFirstOwnerBaseComponent X (.inl (.inr d))) ∧
          d.val.configuration c ≠ H.intermediate c) ↔
        ∃ d : CylHistoryInnerDefect H',
          keep' (auxiliaryLiftFirstOwnerBaseComponent Y (.inl (.inr d))) ∧
            d.val.configuration (c + t) ≠ H'.intermediate (c + t) :=
      e₁.exists_congr fun d => and_congr (component (.inl (.inr d))) (h₁ d c hc)
    have eq₂ : (∃ d : ↥F,
        keep (auxiliaryLiftFirstOwnerBaseComponent X (.inr d)) ∧
          d.val.configuration c ≠ H.finalSurface c) ↔
        ∃ d : ↥F', keep' (auxiliaryLiftFirstOwnerBaseComponent Y (.inr d)) ∧
          d.val.configuration (c + t) ≠ H'.finalSurface (c + t) :=
      e₂.exists_congr fun d => and_congr (component (.inr d)) (h₂ d c hc)
    obtain ⟨src₀, src₁, src₂⟩ := auxiliaryLiftFirstRestrictedStepChanges_iff_owner X h₃M keep c
    obtain ⟨dst₀, dst₁, dst₂⟩ := auxiliaryLiftFirstRestrictedStepChanges_iff_owner Y h₃N keep' (c + t)
    have ht := spin_eq_of_change_iff (ref c hc) (src₀.trans (eq₀.trans dst₀.symm))
    have hj := spin_eq_of_change_iff ht (src₁.trans (eq₁.trans dst₁.symm))
    exact ⟨ht, hj, spin_eq_of_change_iff hj (src₂.trans (eq₂.trans dst₂.symm))⟩
  refine ⟨Y, hH, hJ, hI, eBase, masks, trace, ?_⟩
  intro C c hc
  obtain ⟨ht, hj, hi⟩ := trace (· = C) c hc
  have hk : (fun C' => eBase.connectedComponentEquiv.symm C' = C) =
      (fun C' => C' = eBase.connectedComponentEquiv C) := by
    funext C'
    apply propext
    exact eBase.connectedComponentEquiv.symm_apply_eq
  rw [hk] at ht hj hi
  unfold auxiliaryLiftFirstRestrictedStageChange
  dsimp only
  rw [← ht, ← hj, ← hi, ← ref c hc]

end TiltedIsing.Impl.RG
