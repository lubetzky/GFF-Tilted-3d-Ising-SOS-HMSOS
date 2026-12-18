-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartExcess
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderData

/-! # Excess in the chart observation

The joint-limit record includes the total excess of each complete group
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  The chart pairing preserves this
field atom by atom, including the vertical-stage contribution.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The energy allocated to an atom is the excess recorded by its history. -/
theorem interfaceKernelLawAtomEnergy_eq_excess
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) :
    interfaceProposedGroupEnergy z = z.history.excess := by
  let X := z.history
  let τ : PeriodicTorusSurface n a b := ⟨X.lower.finalSurface, X.lower.finalPeriodic⟩
  have hv := combineAxisDefectFamily_energy τ X.verticalDefects X.verticalSeparated
  change (TiltedIsing.isingEnergy n (combineAxisDefectFamily n a b 2 X.lower.finalSurface
    X.verticalDefects X.verticalSeparated) : ℤ) - TiltedIsing.isingEnergy n X.lower.finalSurface =
    ∑ d ∈ X.verticalDefects, ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
      TiltedIsing.isingEnergy n X.lower.finalSurface) at hv
  rw [← X.interfaceIsPatch] at hv
  have hv' := congrArg (fun j : ℤ => (j : ℝ)) hv
  push_cast at hv'
  rw [interfaceProposedGroupEnergy_eq, CompleteInterfaceHistory.excess_eq_stages]
  change (∑ C : (historyOverlapGraph X.lower).ConnectedComponent, historyComponentExcess X.lower C) +
    ∑ d ∈ X.verticalDefects, (axisTorusDefectExcess d : ℝ) =
    X.lower.excess + ((TiltedIsing.isingEnergy n X.interface : ℝ) -
      TiltedIsing.isingEnergy n X.lower.finalSurface)
  have hlow := sosPositiveHistory_excess_eq_sum_componentExcess X.lower
  simp only [sosComponentTotalExcess_eq_historyComponentExcess] at hlow
  rw [hlow, hv']
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact axisTorusDefectExcess_eq d

/-- Paired atoms contribute the same natural excess to the joint record. -/
theorem interfaceKernelLawAtomExcess_eq_of_chart_swap
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (H : InterfaceAtomChartSwap ch ch' P hψP o r z z') :
    ⌊z.history.excess⌋₊ = ⌊z'.history.excess⌋₊ := by
  apply congrArg Nat.floor
  rw [← interfaceKernelLawAtomEnergy_eq_excess, ← interfaceKernelLawAtomEnergy_eq_excess]
  exact interfaceAtomChartSwap_energy H

/-- An atom pairing for two complete groups preserves the excess field of
`interfaceGroupDatum`. -/
theorem interfaceKernelLawGroupExcess_eq_of_chart_swap
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ)
    (e : ↥(interfaceGroupAtoms G) ≃ ↥(interfaceGroupAtoms G'))
    (paired : ∀ z, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (x : ℤ × ℤ) :
    (interfaceGroupDatum enl G x).excess = (interfaceGroupDatum enl' G' x).excess := by
  change (∑ z ∈ interfaceGroupAtoms G, ⌊z.history.excess⌋₊) =
    ∑ z ∈ interfaceGroupAtoms G', ⌊z.history.excess⌋₊
  rw [← Finset.sum_coe_sort (interfaceGroupAtoms G), ← Finset.sum_coe_sort (interfaceGroupAtoms G')]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨H⟩ := paired z
  exact interfaceKernelLawAtomExcess_eq_of_chart_swap H

/-- The component and group pairings restrict the ambient atom pairing to the
atoms belonging to a complete observed group. -/
theorem interfaceKernelLawGroupAtoms_equiv_of_regrouping
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (hG : G ⊆ interfacePerturbedExpandedComponents B)
    (hG' : G' ⊆ interfacePerturbedExpandedComponents B')
    (e : ↥B ≃ ↥B')
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D (z : ↥B), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1)
    (hK : ∀ D, D.1 ∈ G ↔ (E D).1 ∈ G') :
    ∃ f : ↥(interfaceGroupAtoms G) ≃ ↥(interfaceGroupAtoms G'),
      ∀ z, (f z).1 = (e ⟨z.1, by
        obtain ⟨D, hD, hz⟩ := Finset.mem_biUnion.mp z.2
        obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp (hG hD)
        exact (hC ▸ EnlargedGas.mixedComponent_subset _ _ C) hz⟩).1 := by
  have sub (D : Finset (InterfaceAtomOf M)) (hD : D ∈ interfacePerturbedExpandedComponents B) :
      D ⊆ B := by
    obtain ⟨C, rfl⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp hD
    exact EnlargedGas.mixedComponent_subset _ _ C
  have sub' (D : Finset (InterfaceAtomOf M')) (hD : D ∈ interfacePerturbedExpandedComponents B') :
      D ⊆ B' := by
    obtain ⟨C, rfl⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp hD
    exact EnlargedGas.mixedComponent_subset _ _ C
  have hs : interfaceGroupAtoms G ⊆ B := by
    intro z hz
    obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp hz
    exact sub D (hG hD) hzD
  have hs' : interfaceGroupAtoms G' ⊆ B' := by
    intro z hz
    obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp hz
    exact sub' D (hG' hD) hzD
  have he (z : ↥B) : z.1 ∈ interfaceGroupAtoms G ↔ (e z).1 ∈ interfaceGroupAtoms G' := by
    constructor
    · intro hz
      obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp hz
      let d : ↥(interfacePerturbedExpandedComponents B) := ⟨D, hG hD⟩
      exact Finset.mem_biUnion.mpr ⟨(E d).1, (hK d).mp hD, (hE d z).mp hzD⟩
    · intro hz
      obtain ⟨D', hD', hzD'⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨d, hd⟩ := E.surjective ⟨D', hG' hD'⟩
      have hmem : (E d).1 ∈ G' := by simpa only [hd] using hD'
      have hzmem : (e z).1 ∈ (E d).1 := by simpa only [hd, id_eq] using hzD'
      exact Finset.mem_biUnion.mpr ⟨d.1, (hK d).mpr hmem, (hE d z).mpr hzmem⟩
  let l : ↥(interfaceGroupAtoms G) ≃ {z : ↥B // z.1 ∈ interfaceGroupAtoms G} :=
    { toFun := fun z => ⟨⟨z.1, hs z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let l' : ↥(interfaceGroupAtoms G') ≃ {z : ↥B' // z.1 ∈ interfaceGroupAtoms G'} :=
    { toFun := fun z => ⟨⟨z.1, hs' z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨l.trans ((e.subtypeEquiv he).trans l'.symm), fun _ => rfl⟩

/-- The actual two-level regrouping correspondence preserves the excess
field of each paired complete group. -/
theorem interfaceKernelLawGroupExcess_eq_of_regrouping_chart_swap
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
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (x : ℤ × ℤ) :
    (interfaceGroupDatum enl G x).excess = (interfaceGroupDatum enl' G' x).excess := by
  obtain ⟨f, hf⟩ := interfaceKernelLawGroupAtoms_equiv_of_regrouping M M' B B' G G' hG hG' e E hE hK
  apply interfaceKernelLawGroupExcess_eq_of_chart_swap M M' G G' ch ch' P hψP o r f _ enl enl' x
  intro z
  rw [hf z]
  apply paired ⟨z.1, ?_⟩
  obtain ⟨D, hD, hz⟩ := Finset.mem_biUnion.mp z.2
  obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp (hG hD)
  exact (hC ▸ EnlargedGas.mixedComponent_subset _ _ C) hz

/-- In particular, the excess field agrees for actual regrouped groups. -/
theorem interfaceKernelLawGroupExcess_eq_of_observed_chart_swap
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (hG : G ∈ interfacePerturbedRegroupedComponents B enl)
    (hG' : G' ∈ interfacePerturbedRegroupedComponents B' enl')
    (e : ↥B ≃ ↥B')
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D (z : ↥B), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1)
    (hK : ∀ D, D.1 ∈ G ↔ (E D).1 ∈ G')
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ)
    (paired : ∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (x : ℤ × ℤ) :
    (interfaceGroupDatum enl G x).excess = (interfaceGroupDatum enl' G' x).excess := by
  have hs : G ⊆ interfacePerturbedExpandedComponents B := by
    obtain ⟨C, rfl⟩ := (EnlargedGas.mem_mixedComponents _ _ G).mp hG
    exact EnlargedGas.mixedComponent_subset _ _ C
  have hs' : G' ⊆ interfacePerturbedExpandedComponents B' := by
    obtain ⟨C, rfl⟩ := (EnlargedGas.mem_mixedComponents _ _ G').mp hG'
    exact EnlargedGas.mixedComponent_subset _ _ C
  exact interfaceKernelLawGroupExcess_eq_of_regrouping_chart_swap M M' B B' G G' hs hs'
    e E hE hK ch ch' P hψP o r paired enl enl' x

end
end TiltedIsing.Impl.Interface
