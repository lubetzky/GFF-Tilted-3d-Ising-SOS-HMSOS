-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRangeTransport

/-! # Reading an auxiliary history from its final interface -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

section Family

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {φ : Cube → Bool}

private theorem cylAxisDefect_support_mem_iff (d : CylAxisDefect P i φ)
    (q : CylAxisSquareTorus P i) :
    q ∈ d.support ↔ ∃ c, d.configuration c ≠ φ c ∧ QuotientAddGroup.mk (axisPlanePoint i c) = q := by
  constructor
  · intro hq
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hv : v ∈ axisDefectSupport i d.configuration φ := by
      rw [d.supportLiftEq]
      exact hq
    rw [axisDefectSupport_eq_changedCube_image] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    have hv := axisDefectSupport_of_spin_ne i d.configuration φ c hc
    rw [d.supportLiftEq] at hv
    exact hv

private theorem cylPatch_support_mem_iff (F : Finset (CylAxisDefect P i φ))
    (hF : CylAxisDefectFamilySeparated F) (q : CylAxisSquareTorus P i) :
    (∃ d ∈ F, q ∈ d.support) ↔
      ∃ c, combineCylAxisDefectFamily P i φ F hF c ≠ φ c ∧ QuotientAddGroup.mk (axisPlanePoint i c) = q := by
  constructor
  · rintro ⟨d, hd, hq⟩
    obtain ⟨c, hc, rfl⟩ := (cylAxisDefect_support_mem_iff d q).mp hq
    exact ⟨c, (combineCylAxisDefectFamily_eq_on_support F hF d hd c hq).symm ▸ hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    by_contra! h
    exact hc (combineCylAxisDefectFamily_eq_off_support F hF c h)

private theorem cylAxisSupport_subset_of_cover (d e : CylAxisDefect P i φ)
    (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F) (he : e ∈ F)
    (hCover : ∀ y ∈ d.support, ∃ f ∈ F, y ∈ f.support)
    (x : CylAxisSquareTorus P i) (hxd : x ∈ d.support) (hxe : x ∈ e.support) :
    d.support ⊆ e.support := by
  intro y hyd
  have hp := d.connected x y hxd hyd
  induction hp with
  | refl => exact hxe
  | @tail u v _ huv hu =>
    obtain ⟨f, hf, hv⟩ := hCover v huv.2.1
    by_cases hef : e = f
    · exact hef.symm ▸ hv
    · exact (hF e he f hf hef u (hu huv.1) v hv (Or.inr huv.2.2)).elim

/-- Separated connected defects are recovered from the transverse components of their patch. -/
theorem cylAxisDefectFamily_eq_of_patch_eq (F G : Finset (CylAxisDefect P i φ))
    (hF : CylAxisDefectFamilySeparated F) (hG : CylAxisDefectFamilySeparated G)
    (hneF : ∀ d ∈ F, d.support.Nonempty) (hneG : ∀ d ∈ G, d.support.Nonempty)
    (hp : combineCylAxisDefectFamily P i φ F hF = combineCylAxisDefectFamily P i φ G hG) :
    F = G := by
  have huv (q : CylAxisSquareTorus P i) :
      (∃ d ∈ F, q ∈ d.support) ↔ ∃ d ∈ G, q ∈ d.support := by
    rw [cylPatch_support_mem_iff F hF, cylPatch_support_mem_iff G hG, hp]
  have belongs (d e : CylAxisDefect P i φ) (hd : d ∈ F) (he : e ∈ G)
      (x : CylAxisSquareTorus P i) (hxd : x ∈ d.support) (hxe : x ∈ e.support) : d = e := by
    have hs : d.support = e.support := Set.Subset.antisymm
      (cylAxisSupport_subset_of_cover d e G hG he (fun q hq => (huv q).mp ⟨d, hd, hq⟩) x hxd hxe)
      (cylAxisSupport_subset_of_cover e d F hF hd (fun q hq => (huv q).mpr ⟨e, he, hq⟩) x hxe hxd)
    apply CylAxisDefect.ext_of_configuration_support ?_ hs
    funext c
    by_cases hc : axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
    · have hec : axisPlanePoint i c ∈ cylAxisSupportLift P i e.support := hs ▸ hc
      rw [← combineCylAxisDefectFamily_eq_on_support F hF d hd c hc,
        ← combineCylAxisDefectFamily_eq_on_support G hG e he c hec, hp]
    · have hoff (a : CylAxisDefect P i φ)
          (ha : axisPlanePoint i c ∉ cylAxisSupportLift P i a.support) :
          a.configuration c = φ c := by
        by_contra hn
        have hn' := axisDefectSupport_of_spin_ne i a.configuration φ c hn
        rw [a.supportLiftEq] at hn'
        exact ha hn'
      exact (hoff d hc).trans (hoff e (hs ▸ hc)).symm
  apply Finset.Subset.antisymm
  · intro d hd
    obtain ⟨x, hx⟩ := hneF d hd
    obtain ⟨e, he, hxe⟩ := (huv x).mp ⟨d, hd, hx⟩
    exact (belongs d e hd he x hx hxe).symm ▸ he
  · intro e he
    obtain ⟨x, hx⟩ := hneG e he
    obtain ⟨d, hd, hxd⟩ := (huv x).mpr ⟨e, he, hx⟩
    exact belongs d e hd he x hxd hx ▸ hd

private theorem cylAxisDefectFamily_heq_of_patch_eq {ψ : Cube → Bool}
    (href : φ = ψ) (F : Finset (CylAxisDefect P i φ)) (G : Finset (CylAxisDefect P i ψ))
    (hF : CylAxisDefectFamilySeparated F) (hG : CylAxisDefectFamilySeparated G)
    (hneF : ∀ d ∈ F, d.support.Nonempty) (hneG : ∀ d ∈ G, d.support.Nonempty)
    (hp : combineCylAxisDefectFamily P i φ F hF = combineCylAxisDefectFamily P i ψ G hG) :
    HEq F G := by
  subst ψ
  exact heq_of_eq (cylAxisDefectFamily_eq_of_patch_eq F G hF hG hneF hneG hp)

end Family

/-- On one matching cylinder the final interface determines each sorting stage
and, in turn, all the canonical defect families. -/
theorem auxiliaryHistory_interface_injective (S : InterfaceMatchingSector) :
    Function.Injective (fun X : AuxiliaryInterfaceHistory S => X.history.interface) := by
  intro X Y hI
  change X.history.interface = Y.history.interface at hI
  have hLower : X.history.lower.finalSurface = Y.history.lower.finalSurface := by
    rw [← X.history.verticalTetris, ← Y.history.verticalTetris, hI]
  have hMid : X.history.lower.intermediate = Y.history.lower.intermediate := by
    by_cases hn : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0
    · rw [← X.innerStep.1 hn, ← Y.innerStep.1 hn, hLower]
    · rw [← (X.innerStep.2 hn).1, ← (Y.innerStep.2 hn).1, hLower]
  have hOuter : X.history.lower.outerDefects = Y.history.lower.outerDefects :=
    cylAxisDefectFamily_eq_of_patch_eq _ _ _ _ X.history.lower.outerSupportsNonempty
      Y.history.lower.outerSupportsNonempty
      (X.history.lower.intermediateIsPatch.symm.trans (hMid.trans Y.history.lower.intermediateIsPatch))
  have hInner := cylAxisDefectFamily_heq_of_patch_eq hMid _ _ _ _
    X.history.lower.innerSupportsNonempty Y.history.lower.innerSupportsNonempty
    (X.history.lower.finalIsPatch.symm.trans (hLower.trans Y.history.lower.finalIsPatch))
  have hVertical := cylAxisDefectFamily_heq_of_patch_eq hLower _ _ _ _
    X.history.verticalNonempty Y.history.verticalNonempty
    (X.history.interfaceIsPatch.symm.trans (hI.trans Y.history.interfaceIsPatch))
  exact AuxiliaryInterfaceHistory.ext'
    (CylCompleteHistory.ext' (CylTwoStepHistory.ext' hOuter hMid hInner hLower) hVertical hI)

end TiltedIsing.Impl.Interface
