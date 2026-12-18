-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartSwap
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarKernel
import TiltedIsing.Impl.Interface.InterfacePlanarSwapExcess

/-! # Exact excess of the paired atoms on two charts -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem chartAtomEnergy_eq_history_excess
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

private theorem interfaceCopyHistory_excess_eq_planar
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c) :
    (interfaceCopyHistory ch H hlow hvert).excess = (H.excess : ℝ) := by
  symm
  exact interfacePerturbed_planarHistory_excess_eq_of_copy H
    (interfaceCopyHistory ch H hlow hvert) rfl (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj ch.neighbors (interface_off_window ch H hlow hvert) rfl

/-- A paired chart atom has the same full allocated excess in both periods. -/
theorem interfaceAtomChartSwap_energy
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (H : InterfaceAtomChartSwap ch ch' P hψP o r z z') :
    interfaceProposedGroupEnergy z = interfaceProposedGroupEnergy z' := by
  rw [chartAtomEnergy_eq_history_excess, chartAtomEnergy_eq_history_excess, H.leftCopy, H.rightCopy,
    interfaceCopyHistory_excess_eq_planar, interfaceCopyHistory_excess_eq_planar]
  exact congrArg (fun k : ℤ => (k : ℝ))
    (interfacePlanarSwap_history_excess (ψ := planarHistory_reference ψ hψ)
      H.history P H.lowerFootprint hψP H.verticalFootprint).symm

/-- Summing the paired atom energies preserves the actual family excess. -/
theorem interfaceExpandedComponentExcess_eq_of_chart_swap
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace) (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ) (e : ↥B ≃ ↥B')
    (paired : ∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) :
    interfaceExpandedComponentExcess M B = interfaceExpandedComponentExcess M' B' := by
  unfold interfaceExpandedComponentExcess
  rw [← Finset.sum_coe_sort B, ← Finset.sum_coe_sort B']
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨H⟩ := paired z
  exact interfaceAtomChartSwap_energy H

end
end TiltedIsing.Impl.Interface
