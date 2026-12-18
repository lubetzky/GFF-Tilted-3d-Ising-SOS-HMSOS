-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairOrder
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import Mathlib.Tactic

/-! # Source displacement on the actual connected retained placement -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- In a connected interaction term with an ordinary block, a selected
tree edge uses a slot of the source. The returned occurrence is the
original black or white slot, in the order of the signed history
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem centeredBilinearHistory_exists_sourceLine {r q : ℕ} (hr : 0 < r)
    {J : Fin (r+1) → Type*} (root : Fin (r+1))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → Σ i, J i)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun i => (b i).1) (fun i => (w i).1)) :
    ∃ k : Fin S.toList.length,
      (b (jetKernelOneStepHistoryBlackEmbedding H.val k)).1 = root ∨
      (w (jetKernelOneStepHistoryWhiteEmbedding H.val k)).1 = root := by
  classical
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
    (fun e => e.1.2) S
  have : Nontrivial (Fin (r+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨v, hv⟩ := (wickSpanningTrees_isTree hS).preconnected.exists_adj_of_nontrivial root
  let e : G.edgeSet := ⟨s(root, v), hv⟩
  let E := jetKernelOneStepEdgeListEquiv S
  let k := E.symm e
  have hpair :=
    (jetKernelOneStep_history_embedding_endpoints S.toList _ _ H.val
      (Finset.mem_filter.mp H.property).2 k).trans
        (congrArg Subtype.val (E.apply_symm_apply e))
  rcases Sym2.eq_iff.mp hpair with ⟨hb, _⟩ | ⟨_, hw⟩
  · exact ⟨k, .inl hb⟩
  · exact ⟨k, .inr hw⟩

/-- The balanced Wick order and the retained label order enumerate
disjoint slots for every outgoing degree. -/
@[expose] noncomputable def nativeCenteredProjectedSlots
    {a t : ℕ} {f : Fin a → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (hk : referenceUV_hasUniquePlacementLabels k)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    Fin q ⊕ (Fin q ⊕ Fin t) ≃ JetKernelOneStepInputSlots f := by
  intro R q
  let n := firstTreeRoleCount R .external
  let e := nativeCenteredExternalLabels β k hk
  let en : (Fin q ⊕ Fin q) ⊕ Fin t ≃ Fin (q+q+n) :=
    (Equiv.sumCongr finSumFinEquiv e.symm).trans finSumFinEquiv
  exact ((Equiv.sumAssoc (Fin q) (Fin q) (Fin t)).symm.trans en).trans
    ((firstTreeBalancedRoleEnum R h).trans (jetKernelOneStepInputEnum f).symm)

/-- The enumeration reads the contracted slots in Wick order and the
surviving slots in the prescribed outgoing label order. -/
theorem nativeCenteredProjectedSlots_apply
    {a t : ℕ} {f : Fin a → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (hk : referenceUV_hasUniquePlacementLabels k)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let slot := (jetKernelOneStepInputEnum f).symm ∘ firstTreeBalancedRoleEnum R h
    let pick := nativeCenteredProjectedSlots β k hk h
    (∀ i : Fin q, pick (.inl i) = slot (Fin.castAdd n (Fin.castAdd q i))) ∧
    (∀ i : Fin q, pick (.inr (.inl i)) = slot (Fin.castAdd n (Fin.natAdd q i))) ∧
    ∀ i : Fin t, pick (.inr (.inr i)) =
      ⟨(referenceUV_placedSlotEquiv k hk i).1, (referenceUV_placedSlotEquiv k hk i).2.val⟩ := by
  classical
  intro R q n slot pick
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro i
  let e := nativeCenteredExternalLabels β k hk
  let p := referenceUV_placedSlotEquiv k hk i
  let v := slot (Fin.natAdd (q+q) (e.symm i))
  change v = ⟨p.1,p.2.val⟩
  have hv := nativeCenteredExternalLabels_apply β k hk h (e.symm i)
  dsimp only at hv
  change k v.1 v.2 = some (e (e.symm i)) at hv
  rw [e.apply_symm_apply] at hv
  have hp := referenceUV_placedSlotEquiv_apply k hk i
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (hk i)
  have hUnique (u : JetKernelOneStepInputSlots f) (hu : k u.1 u.2 = some i) : u = v₀ := by
    have hm : u ∈ Finset.univ.filter (fun p : JetKernelOneStepInputSlots f => k p.1 p.2 = some i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rw [hv₀, Finset.mem_singleton] at hm
    exact hm
  exact (hUnique _ hv).trans (hUnique ⟨p.1,p.2.val⟩ hp).symm

/-- Pin the other leg of the bilinear and move only the source slot on
the selected tree line. The displaced slot is absent from the retained
coordinates, and injectivity gives the exact row or column update
on the balanced Wick placement (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem centeredBilinearHistory_exists_projectedDisplacement {r q t : ℕ} (hr : 0 < r)
    {J : Fin (r+1) → Type*} [DecidableEq (Σ i, J i)]
    (root : Fin (r+1)) (label : Fin 2 ≃ J root)
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ↪ Σ i, J i)
    (H : JetKernelOneStepCompatibleHistories S.toList
      (fun i => (pick (.inl i)).1) (fun i => (pick (.inr (.inl i))).1))
    (pos : Fin 2 → ℝ × ℝ) :
    ∃ (mark : Fin S.toList.length) (black : Bool) (pin mov : Fin 2), pin ≠ mov ∧
      let δ := pos mov - pos pin
      let Δ (k : Σ i, J i) := if k = ⟨root, label mov⟩ then δ else 0
      (∀ i : Fin q, Δ (pick (.inl i)) =
        if black && (i == jetKernelOneStepHistoryBlackEmbedding H.val mark) then δ else 0) ∧
      (∀ i : Fin q, Δ (pick (.inr (.inl i))) =
        if (!black) && (i == jetKernelOneStepHistoryWhiteEmbedding H.val mark) then δ else 0) ∧
      ∀ o : Fin t, Δ (pick (.inr (.inr o))) = 0 := by
  classical
  obtain ⟨mark, hmark⟩ := centeredBilinearHistory_exists_sourceLine hr root S hS
    (fun i => pick (.inl i)) (fun i => pick (.inr (.inl i))) H
  let chooseSlot (black : Bool) : Fin q ⊕ (Fin q ⊕ Fin t) :=
    if black then .inl (jetKernelOneStepHistoryBlackEmbedding H.val mark)
    else .inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.val mark))
  obtain ⟨black, hroot⟩ : ∃ black, (pick (chooseSlot black)).1 = root := by
    rcases hmark with hb | hw
    · exact ⟨true, hb⟩
    · exact ⟨false, hw⟩
  let mov := label.symm (hroot ▸ (pick (chooseSlot black)).2)
  obtain ⟨pin, hpin⟩ := exists_ne mov
  have hslot : pick (chooseSlot black) = ⟨root, label mov⟩ := by
    rw [show label mov = hroot ▸ (pick (chooseSlot black)).2 from label.apply_symm_apply _]
    exact Sigma.ext hroot (eqRec_heq (φ := J) hroot (pick (chooseSlot black)).2).symm
  refine ⟨mark, black, pin, mov, hpin, ?_⟩
  dsimp only
  simp_rw [← hslot, pick.injective.eq_iff]
  cases black <;> simp [chooseSlot, beq_iff_eq]

end TiltedIsing.Impl.Reference.Packet7R1
