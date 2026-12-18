-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainDecode
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainCanonical
import Mathlib.Tactic

/-! # The full section coordinates of a labelled correction placement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The section coordinates in grouped black, white and receiving order. -/
@[expose] noncomputable def physicalT3ChainCoordinates {ι : Type*} {color : ι → Bool} {output : Fin 4 → ι}
    {n : ℕ} (b : PhysicalT3ChainPlacements color output n) : Fin (n+n+4) → ι :=
  physicalT3ChainSlotValue b.1.val (color ∘ output) b.2.1.start b.2.1.path ∘
    physicalT3ChainGroupedSlots (color ∘ output) (physicalT3ChainLinkOrder b.1)

/-- The grouped receiving block is exactly the original upper word. -/
theorem physicalT3_chainCoordinates_receiving {ι : Type*} {color : ι → Bool} {output : Fin 4 → ι}
    {n : ℕ} (b : PhysicalT3ChainPlacements color output n) (l : Fin 4) :
    physicalT3ChainCoordinates b (Fin.natAdd (n+n) l) = output l := by
  change physicalT3ChainSlotValue b.1.val (color ∘ output) b.2.1.start b.2.1.path
    (physicalT3ChainGroupedSlots (color ∘ output) (physicalT3ChainLinkOrder b.1) (Fin.natAdd (n+n) l)) = _
  rw [physicalT3_chainGroupedSlots_receiving]
  exact (physicalT3_chainSlotValue_moving _ _ _ _ l _).trans (b.2.1.receives l)

/-- The grouped contracted blocks obey the physical colour mask. -/
theorem physicalT3_chainCoordinates_contracted {ι : Type*} {color : ι → Bool} {output : Fin 4 → ι}
    {n : ℕ} (b : PhysicalT3ChainPlacements color output n) (i : Fin n) (c : Bool) :
    color (physicalT3ChainCoordinates b (Fin.castAdd 4 (if c then Fin.castAdd n i else Fin.natAdd n i))) = c := by
  let edge := physicalT3ChainLinkOrder b.1
  have h := physicalT3_chainGroupedSlots_color color b.1.val edge b.2.1.start b.2.1.path b.2.1.colors (edge.symm i) c
  rw [b.2.1.start_color] at h
  simpa only [physicalT3ChainCoordinates, Function.comp_apply, edge, Equiv.apply_symm_apply] using h

/-- Slot colours within the same quadratic child are opposite. -/
theorem physicalT3_chainCoordinates_quad {ι : Type*} {color : ι → Bool} {output : Fin 4 → ι}
    {n : ℕ} (b : PhysicalT3ChainPlacements color output n)
    (i : Fin (n+1)) (hi : i ≠ b.2.2.1 none)
    (j k : Fin (physicalT3ChainChildDegree b.2.2.1 i+2)) (hjk : j ≠ k) :
    let order := physicalT3ChainChildOrder (color ∘ output) (physicalT3ChainLinkOrder b.1) b.2.2
    color (physicalT3ChainCoordinates b (order ⟨i,j⟩)) ≠
      color (physicalT3ChainCoordinates b (order ⟨i,k⟩)) := by
  intro order
  have hval (a : Fin (physicalT3ChainChildDegree b.2.2.1 i+2)) :
      physicalT3ChainCoordinates b (order ⟨i,a⟩) =
        physicalT3ChainSlotValue b.1.val (color ∘ output) b.2.1.start b.2.1.path
          (physicalT3ChainChildSlots b.2.2 ⟨i,a⟩) := by
    unfold physicalT3ChainCoordinates
    rw [Function.comp_apply]
    change physicalT3ChainSlotValue _ _ _ _
      ((physicalT3ChainGroupedSlots _ _)
        ((physicalT3ChainGroupedSlots _ _).symm (physicalT3ChainChildSlots b.2.2 ⟨i,a⟩))) = _
    rw [Equiv.apply_symm_apply]
  rw [hval, hval, physicalT3_chainChildSlots_apply, physicalT3_chainChildSlots_apply]
  let role := b.2.2.1.symm i
  have hn : role ≠ none := fun h => hi (b.2.2.1.symm_apply_eq.mp h)
  let E := physicalT3ChainRolePerm b.2.2 role
  let jk : Fin (role.elim 2 (fun _ => 0) + 2) := E j
  let kk : Fin (role.elim 2 (fun _ => 0) + 2) := E k
  have hd : jk ≠ kk := E.injective.ne hjk
  change color (physicalT3ChainSlotValue _ _ _ _ (physicalT3ChainOwnerSlots _ ⟨role,jk⟩)) ≠
    color (physicalT3ChainSlotValue _ _ _ _ (physicalT3ChainOwnerSlots _ ⟨role,kk⟩))
  clear_value jk kk
  clear E
  clear_value role
  cases role with
  | none => exact (hn rfl).elim
  | some s =>
    change Fin 2 at jk kk
    have hc (j : Fin 2) : color (physicalT3ChainSlotValue b.1.val (color ∘ output)
        b.2.1.start b.2.1.path (.inr (s,decide (j = 0)))) = decide (j = 0) := by
      rcases s with ⟨l,t⟩
      have h₁ := congrFun b.2.1.start_color l
      have h₂ := b.2.1.colors l t
      fin_cases j <;> cases hb : color (output l) <;>
        simp_all [physicalT3ChainSlotValue, Function.comp_apply]
    change color (physicalT3ChainSlotValue _ _ _ _ (.inr (s,decide (jk = 0)))) ≠
      color (physicalT3ChainSlotValue _ _ _ _ (.inr (s,decide (kk = 0))))
    rw [hc,hc]
    fin_cases jk <;> fin_cases kk <;> simp_all

/-- The canonical datum determined by the original full word of a
labelled placement. Only the two section colour constraints are used. -/
@[expose] noncomputable def physicalT3ChainPlacementDatum {ι : Type*} (coord : ι → JetLeg × Pt)
    {output : Fin 4 → ι} {n : ℕ}
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output n) :
    {d : JetKernelOneStepColorDatum (n+1) // d.pairs = n ∧ d.external = 4} := by
  let full := coord ∘ physicalT3ChainCoordinates b
  have hB j (h : (j : Fin (n+n+4)).val < n) : (full j).1.1.val % 2 = 0 := by
    let i : Fin n := ⟨j.val,h⟩
    have hj : Fin.castAdd 4 (Fin.castAdd n i) = j := Fin.ext rfl
    have hc := physicalT3_chainCoordinates_contracted b i true
    rw [if_pos rfl, hj] at hc
    exact decide_eq_true_eq.mp hc
  have hW j (h₁ : n ≤ (j : Fin (n+n+4)).val) (h₂ : j.val < n+n) :
      (full j).1.1.val % 2 ≠ 0 := by
    let i : Fin n := ⟨j.val-n,by omega⟩
    have hj : Fin.castAdd 4 (Fin.natAdd n i) = j := by
      apply Fin.ext
      simp only [Fin.val_castAdd, Fin.val_natAdd, i]
      omega
    have hc := physicalT3_chainCoordinates_contracted b i false
    rw [if_neg Bool.false_ne_true, hj] at hc
    exact of_decide_eq_false hc
  exact physicalT3ChainCanonicalDatum ((fun i => decide ((coord i).1.1.val % 2 = 0)) ∘ output)
    (physicalT3ChainLinkOrder b.1) b.2.2 full hB hW

end TiltedIsing.Impl.RG.Packet3
