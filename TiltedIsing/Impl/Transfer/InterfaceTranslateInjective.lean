-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateEnergy
public import TiltedIsing.Impl.Transfer.InterfaceTranslateIdentify

/-! # Injectivity of translation of complete interface histories and atoms -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Translating a complete history is injective. -/
theorem interfaceTranslateHistory_injective {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1) :
    Function.Injective (interfaceTranslateHistory (hφ0 := hφ0) (hφ0' := hφ0') u hφ) := by
  intro X Y h
  apply completeHistory_eq_of_interface
  funext c
  have hc := congrFun (congrArg CompleteInterfaceHistory.interface h) (c + u)
  simpa [physicalInterfaceCubeTranslate] using hc

/-- Translating proposed groups is injective. -/
theorem interfaceAtomTr_injective {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1) :
    Function.Injective (interfaceAtomTr (hφ0 := hφ0) (hφ0' := hφ0') u hφ) := by
  intro G H heq
  have hh : G.history = H.history := interfaceTranslateHistory_injective u hφ
    (congrArg InterfaceProposedGroupHistory.history heq)
  apply interfaceProposedGroupHistory_ext hh
  cases G with
  | mk g gc ga =>
    cases H with
    | mk h hc ha =>
      dsimp at hh
      subst h
      have hs := congrArg (fun A : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ' hφ0' =>
        (⟨A.history, A.component⟩ : Σ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ' hφ0',
          (interfaceBaseOverlapGraph H.lower H.verticalDefects).ConnectedComponent)) heq
      have hcomp := (Sigma.mk.inj_iff.mp hs).2
      apply heq_of_eq
      apply (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ g).connectedComponentEquiv.injective
      exact eq_of_heq hcomp

/-- Translation preserves the sum of allocated energies over any finite family of atoms. -/
theorem interfaceAtomEnergySum_translate {n Θ₁ Θ₂ : ℕ+}
    {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (S : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0)) :
    (∑ a ∈ S.image (interfaceAtomTr (hφ0' := hφ0') u hφ), interfaceProposedGroupEnergy a) =
      ∑ a ∈ S, interfaceProposedGroupEnergy a := by
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl (fun a _ => interfaceProposedGroupEnergy_translate u hφ a)
  · intro a _ b _ hab
    exact interfaceAtomTr_injective u hφ hab

end
end TiltedIsing.Impl.Transfer
