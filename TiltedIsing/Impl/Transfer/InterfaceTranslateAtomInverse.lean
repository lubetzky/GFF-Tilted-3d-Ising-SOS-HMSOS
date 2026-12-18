-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessActual

/-! # Inverse translation of isolated proposed groups -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- An isolated proposed group is uniquely determined by its complete history. -/
theorem interfaceProposedGroup_eq_of_history_eq
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (G H : @InterfaceProposedGroupHistory n a b φ hφ) (hh : G.history = H.history) : G = H := by
  apply interfaceProposedGroupHistory_ext hh
  cases G with
  | mk g gc ga =>
    cases H with
    | mk h hc ha =>
      dsimp at hh
      subst h
      apply heq_of_eq
      obtain ⟨d, hd⟩ := gc.exists_rep
      exact hd.symm.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff hc d).mp (ha d))

/-- Translating a proposed group and then translating it back recovers the group. -/
theorem interfaceAtomTr_inverse
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (hback : φ.1 = physicalInterfaceCubeTranslate (-u) φ'.1)
    (G : @InterfaceProposedGroupHistory n a b φ hφ0) :
    interfaceAtomTr (hφ0' := hφ0) (-u) hback
      (interfaceAtomTr (hφ0' := hφ0') u hφ G) = G := by
  apply interfaceProposedGroup_eq_of_history_eq
  apply completeHistory_eq_of_interface
  funext c
  simp [interfaceAtomTr_history, interfaceTranslateHistory_interface,
    physicalInterfaceCubeTranslate, Prod.sub_def]

/-- The inverse shift realizes every proposed group over the translated surface. -/
theorem interfaceAtomTr_surjective
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (hback : φ.1 = physicalInterfaceCubeTranslate (-u) φ'.1) :
    Function.Surjective (interfaceAtomTr (hφ0 := hφ0) (hφ0' := hφ0') u hφ) := by
  intro G
  refine ⟨interfaceAtomTr (hφ0' := hφ0) (-u) hback G, ?_⟩
  have hf : φ'.1 = physicalInterfaceCubeTranslate (-(-u)) φ.1 := by simpa using hφ
  simpa using interfaceAtomTr_inverse (-u) hback hf G

end
end TiltedIsing.Impl.Transfer
