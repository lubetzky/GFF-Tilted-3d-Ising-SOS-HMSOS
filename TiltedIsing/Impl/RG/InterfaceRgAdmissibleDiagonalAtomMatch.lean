-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasInterface
import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncoding
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness

/-! # Identifying atoms by their three stages in a translated window -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer
open scoped Classical

/-- An atom on the second reference realizes the same changes at each stage
after moving the cube coordinates by the common diagonal shift. -/
def InterfaceRgDiagonalAtomMatch
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (K : ℤ) (a : InterfaceAtomOf M) (b : InterfaceAtomOf N) : Prop :=
  ∀ c : Cube,
    ((b.history.lower.intermediate (c + (K,K,K)) ≠ (interfaceReferenceSurface N).1 (c + (K,K,K))) ↔
      (a.history.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c)) ∧
    ((b.history.lower.finalSurface (c + (K,K,K)) ≠ (interfaceReferenceSurface N).1 (c + (K,K,K))) ↔
      (a.history.lower.finalSurface c ≠ (interfaceReferenceSurface M).1 c)) ∧
    ((b.history.interface (c + (K,K,K)) ≠ (interfaceReferenceSurface N).1 (c + (K,K,K))) ↔
      (a.history.interface c ≠ (interfaceReferenceSurface M).1 c))

/-- The stage correspondence reverses under the inverse diagonal shift. -/
theorem InterfaceRgDiagonalAtomMatch.symm
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    {K : ℤ} {a : InterfaceAtomOf M} {b : InterfaceAtomOf N}
    (h : InterfaceRgDiagonalAtomMatch K a b) : InterfaceRgDiagonalAtomMatch (-K) b a := by
  intro c
  have hshift : c + (-K,-K,-K) + (K,K,K) = c := by
    change c + -(K,K,K) + (K,K,K) = c
    rw [add_assoc, neg_add_cancel, add_zero]
  obtain ⟨h₁, h₂, h₃⟩ := h (c + (-K,-K,-K))
  rw [hshift] at h₁ h₂ h₃
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

private theorem atom_eq_of_stage_surfaces
    {n Θ₁ Θ₂ : ℕ+} {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    {a b : InterfaceAtomOf M}
    (hi : a.history.lower.intermediate = b.history.lower.intermediate)
    (hf : a.history.lower.finalSurface = b.history.lower.finalSurface)
    (hI : a.history.interface = b.history.interface) : a = b := by
  have hLower := sosSmallLocality_history_eq_of_surfaces_eq a.history.lower b.history.lower hi hf
  have hVertical := sosSmallLocality_axisFamily_heq_of_patch_eq hf 2 _ _
    a.history.verticalSeparated b.history.verticalSeparated a.history.verticalNonempty b.history.verticalNonempty
    (a.history.interfaceIsPatch.symm.trans (hI.trans b.history.interfaceIsPatch))
  have hHistory := interfaceCompleteHistory_ext hLower hVertical hI
  apply interfaceProposedGroupHistory_ext hHistory
  apply (cast_heq (congrArg InterfaceBaseComponentCarrierOfHistory hHistory) a.component).symm.trans
  apply heq_of_eq
  apply SimpleGraph.ConnectedComponent.supp_injective
  ext d
  have hd := b.everyMemberBelongs d
  have ha : d ∈ (cast (congrArg InterfaceBaseComponentCarrierOfHistory hHistory) a.component).supp := by
    have hs := interfaceBaseComponent_cast_mem hHistory a.component
      (cast (congrArg InterfaceBaseObjectCarrierOfHistory hHistory).symm d)
    have hcast : cast (congrArg InterfaceBaseObjectCarrierOfHistory hHistory)
        (cast (congrArg InterfaceBaseObjectCarrierOfHistory hHistory).symm d) = d := by simp
    rw [← hcast]
    exact hs.mp (a.everyMemberBelongs _)
  exact iff_of_true ha hd

/-- A stage correspondence determines the target atom on its fixed reference. -/
theorem InterfaceRgDiagonalAtomMatch.right_unique
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    {K : ℤ} {a : InterfaceAtomOf M} {b b' : InterfaceAtomOf N}
    (h : InterfaceRgDiagonalAtomMatch K a b) (h' : InterfaceRgDiagonalAtomMatch K a b') : b = b' := by
  have hs (c : Cube) : c - (K,K,K) + (K,K,K) = c := sub_add_cancel _ _
  have stage (σ τ : Cube → Bool) (hh : ∀ c : Cube,
      σ (c + (K,K,K)) ≠ (interfaceReferenceSurface N).1 (c + (K,K,K)) ↔
        τ (c + (K,K,K)) ≠ (interfaceReferenceSurface N).1 (c + (K,K,K))) : σ = τ := by
    funext c
    have hc := hh (c - (K,K,K))
    rw [hs] at hc
    by_cases hσ : σ c = (interfaceReferenceSurface N).1 c
    · exact hσ.trans ((not_congr hc).mp (not_not_intro hσ) |> not_not.mp).symm
    · have hτ := hc.mp hσ
      generalize σ c = x at *
      generalize τ c = y at *
      generalize (interfaceReferenceSurface N).1 c = z at *
      cases x <;> cases y <;> cases z <;> simp_all
  exact atom_eq_of_stage_surfaces
    (stage _ _ fun c => (h c).1.trans (h' c).1.symm)
    (stage _ _ fun c => (h c).2.1.trans (h' c).2.1.symm)
    (stage _ _ fun c => (h c).2.2.trans (h' c).2.2.symm)

/-- The inverse stage correspondence determines the original atom as well. -/
theorem InterfaceRgDiagonalAtomMatch.left_unique
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    {K : ℤ} {a a' : InterfaceAtomOf M} {b : InterfaceAtomOf N}
    (h : InterfaceRgDiagonalAtomMatch K a b) (h' : InterfaceRgDiagonalAtomMatch K a' b) : a = a' :=
  h.symm.right_unique h'.symm

end TiltedIsing.Impl.RG
