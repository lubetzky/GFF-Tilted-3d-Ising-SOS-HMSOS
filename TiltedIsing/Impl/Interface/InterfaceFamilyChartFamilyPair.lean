-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartAtomPair
import TiltedIsing.Impl.Interface.InterfacePlanarSwapEquiv
import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncoding

/-! # Pairing the actual copied atom families -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem chartAtom_eq_of_history_eq
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z w : @InterfaceProposedGroupHistory n a b φ hφ) (he : z.history = w.history) : z = w := by
  cases z with
  | mk X C hC =>
    cases w with
    | mk Y D hD =>
      dsimp only at he
      subst Y
      obtain ⟨d, hd⟩ := C.exists_rep
      have hc : C = D := hd.symm.trans (hD d)
      subst D
      rfl

private theorem chartCopy_congr
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    {H J : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)}
    (he : H = J) (hH : H.ConfinedTo ch.W) (hJ : J.ConfinedTo ch.W) :
    interfaceCopyHistory ch H hH.1 hH.2 = interfaceCopyHistory ch J hJ.1 hJ.2 := by
  subst J
  rfl

/-- Two atom pairs over the same patch with equal target histories have
equal source atoms. -/
theorem interfaceAtomChartSwap_left_injective
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} (hφP : P ⊆ orientedReferenceFaces φ.1)
    {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z w : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' w' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (A : InterfaceAtomChartSwap ch ch' P hψP o r z z')
    (B : InterfaceAtomChartSwap ch ch' P hψP o r w w')
    (he : z' = w') : z = w := by
  let e := interfacePlanarSwap_equiv (planarHistory_reference φ hφ) (planarHistory_reference ψ hψ)
    P hφP hψP
  let H : InterfacePlanarPatternHistory (planarHistory_reference φ hφ) P :=
    ⟨A.history, A.lowerFootprint, A.verticalFootprint⟩
  let J : InterfacePlanarPatternHistory (planarHistory_reference φ hφ) P :=
    ⟨B.history, B.lowerFootprint, B.verticalFootprint⟩
  have hcopy : interfaceCopyHistory ch' (e H).1 A.lowerConfined' A.verticalConfined' =
      interfaceCopyHistory ch' (e J).1 B.lowerConfined' B.verticalConfined' :=
    A.rightCopy.symm.trans ((congrArg InterfaceProposedGroupHistory.history he).trans B.rightCopy)
  have hlift := interfacePlanarHistoryLift_congr ch' hcopy
    (interfaceCopyHistory_localized ch' (e H).1 A.lowerConfined' A.verticalConfined')
    (interfaceCopyHistory_localized ch' (e J).1 B.lowerConfined' B.verticalConfined')
  have hswap : (e H).1 = (e J).1 :=
    (interfacePlanarHistoryLift_interfaceCopyHistory ch' (e H).1
      A.lowerConfined' A.verticalConfined').symm.trans
      (hlift.trans (interfacePlanarHistoryLift_interfaceCopyHistory ch' (e J).1
        B.lowerConfined' B.verticalConfined'))
  have hHJ := congrArg Subtype.val (e.injective (Subtype.ext hswap))
  exact chartAtom_eq_of_history_eq z w (A.leftCopy.trans
    ((chartCopy_congr ch hHJ ⟨A.lowerConfined, A.verticalConfined⟩ ⟨B.lowerConfined, B.verticalConfined⟩).trans
      B.leftCopy.symm))

/-- Assigning the actual target atoms of the planar swap to a finite family
gives a bijection onto its image. The pairing retains each lifted history. -/
theorem interfaceFamilyChartSwap_exists_of_box
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ)) (hn' : w + 14 < c * (n' : ℝ))
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (P : Set OrientedReferenceFace) (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hbox : ∀ q ∈ P, q.1.1 ∈ planarHistory_cubeBox L U)
    (o : DiagonalPoint) (r : ℝ)
    (hball : ∀ q ∈ P, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    let ch' := interfaceBoxChart n' a' b' c hc hc1 ha' hb' L U w hw hn'
    ∀ (hloc : ∀ z : ↥B, InterfaceHistoryLocalized z.1.history ch),
    let H := fun z : ↥B => interfacePlanarHistoryLift z.1.history ch (hloc z)
    (∀ z : ↥B, ∀ d, (H z).lower.assignedFootprint d ⊆ P) →
    (∀ z : ↥B, ∀ d : ↥(H z).vertical, (H z).assignedFootprint (.inr d) ⊆ P) →
    ∃ (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)) (e : ↥B ≃ ↥B'),
      ∀ z : ↥B, ∃ A : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1, A.history = H z := by
  intro ch ch' hloc H hP hD
  have hp (z : ↥B) := interfacePlanarHistoryLift_confined ch z.1.history (hloc z)
  have ht (z : ↥B) : ∃ z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ,
      ∃ A : InterfaceAtomChartSwap ch ch' P hψP o r z.1 z', A.history = H z :=
    interfaceAtomChartSwap_exists_of_box c hc hc1 ha hb ha' hb' L U w hw hn hn' (H z)
      P (hP z) hψP (hD z) hbox o r hball z.1 (hp z).1 (hp z).2
      (interfaceCopyHistory_lift ch z.1.history (hloc z)).symm
  let f (z : ↥B) := Classical.choose (ht z)
  have hf (z : ↥B) : ∃ A : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (f z),
      A.history = H z := Classical.choose_spec (ht z)
  have hi : Function.Injective f := by
    intro z w he
    obtain ⟨A, _⟩ := hf z
    obtain ⟨C, _⟩ := hf w
    exact Subtype.ext (interfaceAtomChartSwap_left_injective hφP A C he)
  let B' := (Finset.univ : Finset (↥B)).image f
  let mapped (z : ↥B) : ↥B' := ⟨f z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩
  have hto : Function.Bijective mapped := by
    constructor
    · intro z w he
      exact hi (congrArg Subtype.val he)
    · intro z'
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp z'.2
      exact ⟨z, Subtype.ext hz⟩
  exact ⟨B', Equiv.ofBijective mapped hto, hf⟩

end
end TiltedIsing.Impl.Interface
