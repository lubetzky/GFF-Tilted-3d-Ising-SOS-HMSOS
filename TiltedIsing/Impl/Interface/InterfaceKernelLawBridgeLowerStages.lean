-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservationCode
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeExcess

/-! # Lower-stage changes on a common chart

The paired atoms in the restricted kernel retain their lower-stage cube changes
on the common chart (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Both lower-stage change predicates agree on the common chart sheets for
atoms paired by the actual planar reference swap. -/
theorem interfaceAtomChartSwap_lowerChanges_on_sheets
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (A : InterfaceAtomChartSwap ch ch' P hψP o r z z')
    (c : Cube) (hc : c ∈ ch.W) (hc' : c ∈ ch'.W) :
    (z.history.lower.intermediate c ≠ φ.1 c ↔ z'.history.lower.intermediate c ≠ ψ.1 c) ∧
    (z.history.lower.finalSurface c ≠ z.history.lower.intermediate c ↔
      z'.history.lower.finalSurface c ≠ z'.history.lower.intermediate c) := by
  let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ)
    A.history P A.lowerFootprint hψP A.verticalFootprint
  have hi : z.history.lower.intermediate c = A.history.lower.intermediate.1 c := by
    rw [A.leftCopy]
    change (LocalCopy.copy _ _ (ch.W : Set Cube)
      (planarHistory_localize φ ch.W hφ ⟨A.history.lower, A.lowerConfined⟩).intermediate).1
      (QuotientAddGroup.mk c) = _
    rw [LocalCopy.copy_on_patch _ _ _ (ch.inj.mono ch.sheet_subset) _ hc]
    rfl
  have hf : z.history.lower.finalSurface c = A.history.lower.finalState.1 c := by
    rw [A.leftCopy]
    change (LocalCopy.copy _ _ (ch.W : Set Cube) (interfaceLocalFinal ch A.history A.lowerConfined)).1
      (QuotientAddGroup.mk c) = _
    rw [LocalCopy.copy_on_patch _ _ _ (ch.inj.mono ch.sheet_subset) _ hc]
    rfl
  have hi' : z'.history.lower.intermediate c = H'.lower.intermediate.1 c := by
    rw [A.rightCopy]
    change (LocalCopy.copy _ _ (ch'.W : Set Cube)
      (planarHistory_localize ψ ch'.W hψ ⟨H'.lower, A.lowerConfined'⟩).intermediate).1
      (QuotientAddGroup.mk c) = _
    rw [LocalCopy.copy_on_patch _ _ _ (ch'.inj.mono ch'.sheet_subset) _ hc']
    rfl
  have hf' : z'.history.lower.finalSurface c = H'.lower.finalState.1 c := by
    rw [A.rightCopy]
    change (LocalCopy.copy _ _ (ch'.W : Set Cube) (interfaceLocalFinal ch' H' A.lowerConfined')).1
      (QuotientAddGroup.mk c) = _
    rw [LocalCopy.copy_on_patch _ _ _ (ch'.inj.mono ch'.sheet_subset) _ hc']
    rfl
  have h₁ := Set.ext_iff.mp (A.history.lower.rebase_intermediate_changes
    (planarHistory_reference ψ hψ) P A.lowerFootprint hψP) c
  have h₂ := Set.ext_iff.mp (A.history.lower.rebase_final_changes
    (planarHistory_reference ψ hψ) P A.lowerFootprint hψP) c
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  rw [hi, hf, hi', hf']
  constructor
  · exact h₁.symm
  · have hb (a b c d e f : Bool) (h : (a ≠ b ↔ d ≠ e))
        (k : (c ≠ b ↔ f ≠ e)) : (c ≠ a ↔ f ≠ d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all
    exact (hb _ _ _ _ _ _ h₁ h₂).symm

/-- A paired family of actual atoms has the same two group change predicates
on the common chart sheets. -/
theorem interfaceGroup_lowerChanges_on_sheets_of_chart_swap
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ)
    (e : ↥(interfaceGroupAtoms G) ≃ ↥(interfaceGroupAtoms G'))
    (paired : ∀ z, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (c : Cube) (hc : c ∈ ch.W) (hc' : c ∈ ch'.W) :
    (c ∈ interfaceGroupFirstStageSet G ↔ c ∈ interfaceGroupFirstStageSet G') ∧
    (c ∈ interfaceGroupSecondStageSet G ↔ c ∈ interfaceGroupSecondStageSet G') := by
  have hp (z : ↥(interfaceGroupAtoms G)) :=
    interfaceAtomChartSwap_lowerChanges_on_sheets (Classical.choice (paired z)) c hc hc'
  constructor
  · change (∃ z ∈ interfaceGroupAtoms G, z.history.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c) ↔
      (∃ z ∈ interfaceGroupAtoms G', z.history.lower.intermediate c ≠ (interfaceReferenceSurface M').1 c)
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(e ⟨z, hz⟩).1, (e ⟨z, hz⟩).2, (hp ⟨z, hz⟩).1.mp h⟩
    · rintro ⟨z, hz, h⟩
      let w := e.symm ⟨z, hz⟩
      have hw : (e w).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
      exact ⟨w.1, w.2, (hp w).1.mpr (by simpa only [hw] using h)⟩
  · change (∃ z ∈ interfaceGroupAtoms G, z.history.lower.finalSurface c ≠ z.history.lower.intermediate c) ↔
      (∃ z ∈ interfaceGroupAtoms G', z.history.lower.finalSurface c ≠ z.history.lower.intermediate c)
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(e ⟨z, hz⟩).1, (e ⟨z, hz⟩).2, (hp ⟨z, hz⟩).2.mp h⟩
    · rintro ⟨z, hz, h⟩
      let w := e.symm ⟨z, hz⟩
      have hw : (e w).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
      exact ⟨w.1, w.2, (hp w).2.mpr (by simpa only [hw] using h)⟩

/-- The actual regrouping correspondence preserves both lower-stage changes
at cubes on the common chart sheets. -/
theorem interfaceRegrouped_lowerChanges_on_sheets_of_chart_swap
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (hG : G ⊆ interfacePerturbedExpandedComponents B)
    (hG' : G' ⊆ interfacePerturbedExpandedComponents B')
    (e : ↥B ≃ ↥B')
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D (z : ↥B), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1)
    (hK : ∀ D, D.1 ∈ G ↔ (E D).1 ∈ G')
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ)
    (paired : ∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (c : Cube) (hc : c ∈ ch.W) (hc' : c ∈ ch'.W) :
    (c ∈ interfaceGroupFirstStageSet G ↔ c ∈ interfaceGroupFirstStageSet G') ∧
    (c ∈ interfaceGroupSecondStageSet G ↔ c ∈ interfaceGroupSecondStageSet G') := by
  obtain ⟨f, hf⟩ := interfaceKernelLawGroupAtoms_equiv_of_regrouping M M' B B' G G' hG hG' e E hE hK
  apply interfaceGroup_lowerChanges_on_sheets_of_chart_swap M M' G G' ch ch' P hψP o r f _ c hc hc'
  intro z
  rw [hf z]
  apply paired ⟨z.1, ?_⟩
  obtain ⟨D, hD, hz⟩ := Finset.mem_biUnion.mp z.2
  obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp (hG hD)
  exact (hC ▸ EnlargedGas.mixedComponent_subset _ _ C) hz

end
end TiltedIsing.Impl.Interface
