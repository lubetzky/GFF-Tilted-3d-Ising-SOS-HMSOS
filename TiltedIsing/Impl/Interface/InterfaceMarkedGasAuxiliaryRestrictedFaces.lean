-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import Mathlib.Order.Filter.Finite

/-! # Finite contact surfaces for all restrictions of an active auxiliary history -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem verticalEnds_of_finite_choice (σ : Cube → Bool)
    (A : Finset (Cube → Bool)) (hends : ∀ f ∈ A, HasVerticalEnds f)
    (hchoice : ∀ c, ∃ f ∈ A, σ c = f c) : HasVerticalEnds σ := by
  intro x
  have hl (f : Cube → Bool) (hf : f ∈ A) :
      ∀ᶠ z : ℤ in atBot, column f x z = true := by
    obtain ⟨l, h⟩ := (hends f hf x).1
    exact eventually_atBot.mpr ⟨l - 1, fun z hz => h z (by omega)⟩
  have hr (f : Cube → Bool) (hf : f ∈ A) :
      ∀ᶠ z : ℤ in atTop, column f x z = false :=
    eventually_atTop.mpr (hends f hf x).2
  have hleft := (A.eventually_all.mpr hl).mono (fun z hz => by
    obtain ⟨f, hf, he⟩ := hchoice (setCubeCoord (x.1, x.2, 0) 2 z)
    exact he.trans (hz f hf))
  have hright := (A.eventually_all.mpr hr).mono (fun z hz => by
    obtain ⟨f, hf, he⟩ := hchoice (setCubeCoord (x.1, x.2, 0) 2 z)
    exact he.trans (hz f hf))
  obtain ⟨l, hl'⟩ := eventually_atBot.mp hleft
  exact ⟨⟨l, fun z hz => hl' z hz.le⟩, eventually_atTop.mp hright⟩

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {τ : Cube → Bool}

private theorem cylRebase_verticalEnds {τ' : Cube → Bool} (hτ' : HasVerticalEnds τ')
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F) :
    HasVerticalEnds (rebaseCylAxisDefectPatch F hF τ') := by
  apply verticalEnds_of_finite_choice _ (insert τ' (F.image CylAxisDefect.configuration))
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hτ'
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
      exact d.periodicBubbleFree.2.1
  · intro c
    by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
    · obtain ⟨d, hd, hc⟩ := h
      refine ⟨d.configuration, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, rfl⟩), ?_⟩
      rw [rebaseCylAxisDefectPatch, ite_eq_left ⟨d, hd, hc⟩]
      exact combineCylAxisDefectFamily_eq_on_support F hF d hd c hc
    · exact ⟨τ', Finset.mem_insert_self _ _, by rw [rebaseCylAxisDefectPatch, ite_eq_right h]⟩

/-- A finite family patch preserves the vertical ends of the reference and its states. -/
theorem cylCombine_verticalEnds (hτ : HasVerticalEnds τ)
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F) :
    HasVerticalEnds (combineCylAxisDefectFamily P i τ F hF) := by
  apply verticalEnds_of_finite_choice _ (insert τ (F.image CylAxisDefect.configuration))
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hτ
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
      exact d.periodicBubbleFree.2.1
  · intro c
    by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
    · obtain ⟨d, hd, hc⟩ := h
      exact ⟨d.configuration, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, rfl⟩),
        combineCylAxisDefectFamily_eq_on_support F hF d hd c hc⟩
    · exact ⟨τ, Finset.mem_insert_self _ _,
        combineCylAxisDefectFamily_eq_off_support F hF c (fun d hd hdc => h ⟨d, hd, hdc⟩)⟩

/-- The restricted patch of an active auxiliary history retains the prescribed vertical ends,
regardless of which lower stages are active. -/
theorem auxiliaryRestrictedInterface_verticalEnds {S : InterfaceMatchingSector}
    (hN : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent X → Prop) :
    HasVerticalEnds (cylInterfaceRestrictedInterface X.history keep) := by
  apply cylRebase_verticalEnds
  apply cylRebase_verticalEnds
  exact cylCombine_verticalEnds (auxiliaryReference_hasVerticalEnds S hN) _ _

/-- The interface used to evaluate the contact indicator of any selected components has
a finite plaquette set on the matching cylinder. -/
theorem auxiliaryRestrictedInterface_plaquettes_finite {S : InterfaceMatchingSector}
    (hN : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent X → Prop) :
    (auxiliaryInterfacePlaquettes S (cylInterfaceRestrictedInterface X.history keep)).Finite :=
  auxiliaryInterfacePlaquettes_finite S hN (auxiliaryRestrictedInterface_periodic X keep)
    (auxiliaryRestrictedInterface_verticalEnds hN X keep)

end
end TiltedIsing.Impl.Interface
