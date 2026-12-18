-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairOrder
import Mathlib.Tactic

/-! # The occupied slots in the order used by the signed pair test -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Enumerate the two contracted colors in Wick order and the outgoing
pair in label order. The result is a bijection on all incoming
occurrences of this placement. -/
@[expose] noncomputable def nativeCenteredPlacementSlots
    {b : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin 2)) (hk : referenceUV_hasUniquePlacementLabels k)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    let R := referenceUV_torusPlacedRole β k
    let m := firstTreeRoleCount R .fastBlack
    Fin m ⊕ (Fin m ⊕ Fin 2) ≃ JetKernelOneStepInputSlots f := by
  intro R m
  let r := firstTreeRoleCount R .external
  let e := nativeCenteredExternalLabels β k hk
  let en : (Fin m ⊕ Fin m) ⊕ Fin 2 ≃ Fin (m+m+r) :=
    (Equiv.sumCongr finSumFinEquiv e.symm).trans finSumFinEquiv
  exact ((Equiv.sumAssoc (Fin m) (Fin m) (Fin 2)).symm.trans en).trans
    ((firstTreeBalancedRoleEnum R h).trans (jetKernelOneStepInputEnum f).symm)

/-- The enumeration uses the same black and white slots as the BBF
integral and the same surviving slots as the outgoing label test. -/
theorem nativeCenteredPlacementSlots_apply
    {b : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin 2)) (hk : referenceUV_hasUniquePlacementLabels k)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    let R := referenceUV_torusPlacedRole β k
    let m := firstTreeRoleCount R .fastBlack
    let r := firstTreeRoleCount R .external
    let slot := (jetKernelOneStepInputEnum f).symm ∘ firstTreeBalancedRoleEnum R h
    let pick := nativeCenteredPlacementSlots β k hk h
    (∀ i : Fin m, pick (.inl i) = slot (Fin.castAdd r (Fin.castAdd m i))) ∧
    (∀ i : Fin m, pick (.inr (.inl i)) = slot (Fin.castAdd r (Fin.natAdd m i))) ∧
    ∀ i : Fin 2, pick (.inr (.inr i)) =
      ⟨(referenceUV_placedSlotEquiv k hk i).1, (referenceUV_placedSlotEquiv k hk i).2.val⟩ := by
  classical
  intro R m r slot pick
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro i
  let e := nativeCenteredExternalLabels β k hk
  let p := referenceUV_placedSlotEquiv k hk i
  let q := slot (Fin.natAdd (m+m) (e.symm i))
  change q = ⟨p.1,p.2.val⟩
  have hq := nativeCenteredExternalLabels_apply β k hk h (e.symm i)
  dsimp only at hq
  change k q.1 q.2 = some (e (e.symm i)) at hq
  rw [e.apply_symm_apply] at hq
  have hp := referenceUV_placedSlotEquiv_apply k hk i
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (hk i)
  have hUnique (u : JetKernelOneStepInputSlots f) (hu : k u.1 u.2 = some i) : u = p₀ := by
    have hm : u ∈ Finset.univ.filter (fun p : JetKernelOneStepInputSlots f => k p.1 p.2 = some i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rw [hp₀, Finset.mem_singleton] at hm
    exact hm
  exact (hUnique _ hq).trans (hUnique ⟨p.1,p.2.val⟩ hp).symm

end TiltedIsing.Impl.Reference.Packet7R1
