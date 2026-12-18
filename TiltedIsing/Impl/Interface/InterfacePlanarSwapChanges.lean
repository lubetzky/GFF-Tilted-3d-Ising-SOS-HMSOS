-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapGraph
public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceChanges

/-! # Spin changes under the planar reference swap

The assembled third stage and the complete history retain their changed cubes
under the common-pattern reference swap (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)

/-- The third stage retains exactly its changed cubes. -/
theorem interfacePlanarSwap_interface_changes :
    {c | (interfacePlanarSwap_history H P hP hψP hD).interface.1 c ≠
      (interfacePlanarSwap_history H P hP hψP hD).lower.finalState.1 c} =
    {c | H.interface.1 c ≠ H.lower.finalState.1 c} := by
  apply planarHistory_rebaseSpin_changes
  intro c hc
  exact interfacePlanarSwap_interface_localAgreement H P hψP hD c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

/-- The complete history retains its changed cubes relative to the reference. -/
theorem interfacePlanarSwap_complete_changes :
    {c | (interfacePlanarSwap_history H P hP hψP hD).interface.1 c ≠ ψ.spin c} =
    {c | H.interface.1 c ≠ φ.spin c} := by
  ext c
  have h₁ := Set.ext_iff.mp (interfacePlanarSwap_interface_changes H P hP hψP hD) c
  have h₂ := Set.ext_iff.mp (H.lower.rebase_final_changes ψ P hP hψP) c
  change (interfacePlanarSwap_history H P hP hψP hD).lower.finalState.1 c ≠ ψ.spin c ↔
    H.lower.finalState.1 c ≠ φ.spin c at h₂
  simp only [Set.mem_setOf_eq] at h₁ ⊢
  have hb (a b c d e f : Bool) (h : (a ≠ b ↔ d ≠ e))
      (k : (b ≠ c ↔ e ≠ f)) : (a ≠ c ↔ d ≠ f) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all
  exact hb _ _ _ _ _ _ h₁ h₂

end
end TiltedIsing.Impl.Interface
