-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalProjection
public import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncoding

/-! # Energy under diagonal translation of actual interface atoms -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The actual base-object equivalence preserves the allocated excess. -/
theorem interfaceMarkedGas_actualDiagonalBaseObject_excess
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ)
    (d : InterfaceBaseObject a.history.lower a.history.verticalDefects) :
    interfaceBaseObjectExcess (interfaceMarkedGasDiagonalHistory K a.history).lower
      (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects
      (interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K d) =
    interfaceBaseObjectExcess a.history.lower a.history.verticalDefects d := by
  cases d with
  | inl C =>
    change historyComponentExcess (sosMixedTranslateHistory K a.history.lower)
      (sosMixedTranslateHistoryComponentEquiv K a.history.lower C) = _
    rw [← sosComponentTotalExcess_eq_historyComponentExcess,
      sosMixedTranslateComponentTotalExcess_eq,
      sosComponentTotalExcess_eq_historyComponentExcess]
    rfl
  | inr d =>
    obtain ⟨N, hN, _⟩ := d.1.periodicBubbleFree
    obtain ⟨P, hP⟩ := a.history.lower.finalPeriodic
    have hd := sosMixedLiftTranslate_isingEnergy N d.1.configuration hN K
    have hp := sosMixedLiftTranslate_isingEnergy P a.history.lower.finalSurface hP K
    change (TiltedIsing.isingEnergy n (sosMixedLiftTranslateConfiguration K d.1.configuration) : ℝ) -
      TiltedIsing.isingEnergy n (sosMixedLiftTranslateConfiguration K a.history.lower.finalSurface) = _
    rw [hd, hp]
    rfl

/-- Diagonal translation preserves the allocated energy of an actual atom. -/
theorem interfaceMarkedGas_actualDiagonalAtom_energy
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    interfaceProposedGroupEnergy (interfaceMarkedGas_actualDiagonalAtom M a K) =
      interfaceProposedGroupEnergy a := by
  let e := interfaceMarkedGas_actualDiagonalBaseObjectEquiv M a K
  let iso := interfaceMarkedGas_actualDiagonalBaseGraphIso M a K
  have hm (d : InterfaceBaseObject a.history.lower a.history.verticalDefects) :
      d ∈ a.component.supp ↔ e d ∈ (iso.connectedComponentEquiv a.component).supp := by
    change (interfaceBaseOverlapGraph _ _).connectedComponentMk d = a.component ↔
      (interfaceBaseOverlapGraph _ _).connectedComponentMk (iso.toEquiv d) =
        iso.connectedComponentEquiv a.component
    exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := iso) (C := a.component) (v := d)).symm
  change (∑ d : InterfaceBaseObject (interfaceMarkedGasDiagonalHistory K a.history).lower
      (interfaceMarkedGasDiagonalHistory K a.history).verticalDefects,
      if d ∈ (iso.connectedComponentEquiv a.component).supp then
        interfaceBaseObjectExcess _ _ d else 0) =
    ∑ d : InterfaceBaseObject a.history.lower a.history.verticalDefects,
      if d ∈ a.component.supp then interfaceBaseObjectExcess _ _ d else 0
  symm
  apply Fintype.sum_equiv e
  intro d
  by_cases h : d ∈ a.component.supp
  · rw [if_pos h, if_pos ((hm d).mp h)]
    exact (interfaceMarkedGas_actualDiagonalBaseObject_excess M a K d).symm
  · rw [if_neg h, if_neg (fun h' => h ((hm d).mpr h'))]

/-- Diagonal translation is injective on actual atoms. -/
theorem interfaceMarkedGas_actualDiagonalAtom_injective
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (K : ℤ) :
    Function.Injective (fun a : InterfaceAtomOf M => interfaceMarkedGas_actualDiagonalAtom M a K) := by
  intro a b hab
  have hl : a.history.lower = b.history.lower := by
    apply (sosMixedTranslateHistoryEquiv K (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M)).injective
    exact congrArg (fun x => x.history.lower) hab
  cases a with
  | mk ah ac ap =>
    cases b with
    | mk bh bc bp =>
      cases ah with
      | mk al av an as ai aa apatch atet =>
        cases bh with
        | mk bl bv bn bs bi ba bpatch btet =>
          dsimp at hl
          subst bl
          have hv : av = bv := by
            apply (sosMixedTranslateAxisDefectFamilyEquiv K).injective
            have hh := congrArg (fun x => x.history) hab
            have hs := congrArg (fun x => (⟨x.lower, x.verticalDefects⟩ :
              Σ h : twoStepHistory n Θ₁ Θ₂
                (sosMixedLiftTranslateReference K (interfaceReferenceSurface M))
                (sosMixedLiftTranslate_monotone K (interfaceReferenceSurface M)
                  (sosPhysicalImageReference_monotone M)),
                Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))) hh
            exact eq_of_heq (Sigma.mk.inj hs).2
          subst bv
          have hi : ai = bi := apatch.trans bpatch.symm
          cases hi
          have hc : ac = bc := by
            apply SimpleGraph.ConnectedComponent.supp_injective
            ext d
            exact ⟨fun _ => bp d, fun _ => ap d⟩
          subst bc
          rfl

/-- Diagonal translation preserves the sum of allocated energies in a family. -/
theorem interfaceMarkedGas_actualDiagonalFamily_energy
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) :
    (∑ a ∈ interfaceMarkedGas_actualDiagonalFamily M B K,
      interfaceProposedGroupEnergy a) = ∑ a ∈ B, interfaceProposedGroupEnergy a := by
  rw [interfaceMarkedGas_actualDiagonalFamily, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    exact interfaceMarkedGas_actualDiagonalAtom_energy M a K
  · intro a ha b hb h
    exact interfaceMarkedGas_actualDiagonalAtom_injective M K h

/-- The low-cost comparison is invariant for any choice of energy threshold. -/
theorem interfaceMarkedGas_actualDiagonalFamily_cost_iff
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : Finset (InterfaceAtomOf M)) (K : ℤ) (threshold : ℝ) :
    threshold * (∑ a ∈ interfaceMarkedGas_actualDiagonalFamily M B K,
        interfaceProposedGroupEnergy a) <
      (familyPattern (interfaceMarkedGas_actualDiagonalFamily M B K)).card ↔
    threshold * (∑ a ∈ B, interfaceProposedGroupEnergy a) < (familyPattern B).card := by
  rw [interfaceMarkedGas_actualDiagonalFamily_energy,
    interfaceMarkedGas_actualDiagonalFamily_pattern_card]

end
end TiltedIsing.Impl.Interface
