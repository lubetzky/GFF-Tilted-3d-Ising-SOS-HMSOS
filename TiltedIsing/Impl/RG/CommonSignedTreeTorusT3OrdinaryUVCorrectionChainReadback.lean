-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainNative
import Mathlib.Tactic

/-! # Recovering the rooted reference chains from the native selected history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The inverse native chain-position map walks from its receiving vertex
towards the primitive by the deficit in depth. -/
theorem physicalT3_taggedQuartic_chainPosition_symm_apply
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    let parent (v : Fin (n+1)) :=
      if hv : v ≠ tag then
        renormalizedAnchorParent G (wickSpanningTrees_isTree hS).connected tag ⟨v,hv⟩
      else tag
    ∀ s : Σ l : Fin 4, Fin (G.dist (recv l) tag),
      ((physicalT3_taggedQuartic_chainPosition a tag hlen hS h π).symm s).val =
        (parent^[G.dist (recv s.1) tag - (s.2.val + 1)]) (recv s.1) := by
  intro G recv parent s
  rfl

/-- The primitive and every successive quadratic child in each native
chain retain their original child labels. -/
@[expose] noncomputable def physicalT3_taggedQuartic_chainPlacement
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    PhysicalT3ReferenceChainVertex (fun l => G.dist (recv l) tag) ≃ Fin (n+1) :=
  ((physicalT3_taggedQuartic_chainPosition a tag hlen hS h π).symm.optionCongr).trans
    (Equiv.optionSubtypeNe tag)

/-- The native placement recovers the owner of every receiving slot,
including outputs with no compensating child. -/
theorem physicalT3_taggedQuartic_chainPlacement_receiving
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    let length (l : Fin 4) := G.dist (recv l) tag
    let place := physicalT3_taggedQuartic_chainPlacement a tag hlen hS h π
    ∀ l, place (physicalT3ReferenceChainReceiving length l) = recv l := by
  intro G recv length place l
  by_cases hl : length l = 0
  · have he : recv l = tag :=
      ((wickSpanningTrees_isTree hS).connected.dist_eq_zero_iff).mp hl
    rw [physicalT3ReferenceChainReceiving, dif_neg (by omega : ¬ 0 < length l), he]
    rfl
  · have hl' : 0 < length l := Nat.pos_of_ne_zero hl
    rw [physicalT3ReferenceChainReceiving, dif_pos hl']
    change ((physicalT3_taggedQuartic_chainPosition a tag hlen hS h π).symm
      ⟨l, ⟨length l - 1, _⟩⟩).val = recv l
    rw [physicalT3_taggedQuartic_chainPosition_symm_apply]
    simp only
    rw [show length l - (length l - 1 + 1) = 0 by omega]
    rfl

/-- For every positive chain step, the reference predecessor is the
native parent of the corresponding child. -/
theorem physicalT3_taggedQuartic_chainPlacement_parent
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    let length (l : Fin 4) := G.dist (recv l) tag
    let pos := physicalT3_taggedQuartic_chainPosition a tag hlen hS h π
    let place := physicalT3_taggedQuartic_chainPlacement a tag hlen hS h π
    ∀ s : Σ l : Fin 4, Fin (length l),
      renormalizedAnchorParent G (wickSpanningTrees_isTree hS).connected tag (pos.symm s) =
        place (physicalT3ReferenceChainParent (some s)) := by
  intro G recv length pos place s
  obtain ⟨l,j⟩ := s
  let ht := (wickSpanningTrees_isTree hS).connected
  let parent (v : Fin (n+1)) :=
    if hv : v ≠ tag then renormalizedAnchorParent G ht tag ⟨v,hv⟩ else tag
  have read (j : Fin (length l)) :
      (pos.symm ⟨l,j⟩).val = (parent^[length l - (j.val+1)]) (recv l) :=
    physicalT3_taggedQuartic_chainPosition_symm_apply a tag hlen hS h π ⟨l,j⟩
  have hp (v : Fin (n+1)) : G.dist (parent v) tag = G.dist v tag - 1 := by
    by_cases hv : v = tag
    · subst v
      simp [parent]
    · simp only [parent, dite_eq_left hv]
      let w := renormalizedAnchorParent G ht tag ⟨v,hv⟩
      have hlt : G.dist w tag < G.dist v tag :=
        renormalizedAnchorParent_decreases G ht tag ⟨v,hv⟩
      have hadj := (renormalizedAnchorParent_adj G ht tag ⟨v,hv⟩).diff_dist_adj (u := tag)
      change G.dist tag w = G.dist tag v ∨ G.dist tag w = G.dist tag v + 1 ∨
        G.dist tag w = G.dist tag v - 1 at hadj
      rw [show G.dist tag v = G.dist v tag from SimpleGraph.dist_comm,
        show G.dist tag w = G.dist w tag from SimpleGraph.dist_comm] at hadj
      change G.dist w tag = G.dist v tag - 1
      omega
  have hj := j.isLt
  have hstep :
      renormalizedAnchorParent G ht tag (pos.symm ⟨l,j⟩) =
        (parent^[length l - j.val]) (recv l) := by
    have h :
        parent (pos.symm ⟨l,j⟩).val = renormalizedAnchorParent G ht tag (pos.symm ⟨l,j⟩) :=
      dif_pos (pos.symm ⟨l,j⟩).property
    rw [← h, read]
    rw [← show length l - (j.val+1) + 1 = length l - j.val by omega]
    exact (Function.iterate_succ_apply' parent _ _).symm
  rw [hstep]
  by_cases hz : j.val = 0
  · rw [physicalT3ReferenceChainParent, if_pos hz]
    change (parent^[length l - j.val]) (recv l) = tag
    apply ht.dist_eq_zero_iff.mp
    simp only [hz, Nat.sub_zero]
    change (fun v => G.dist v tag) ((parent^[length l]) (recv l)) = 0
    exact (physicalT3_chainDepth_iterate_parent parent (fun v => G.dist v tag) hp
      (length l) (recv l)).trans (Nat.sub_self _)
  · rw [physicalT3ReferenceChainParent, if_neg hz]
    change _ = (pos.symm ⟨l, ⟨j.val-1, _⟩⟩).val
    rw [read]
    exact congrArg (fun k : ℕ => (parent^[k]) (recv l)) (by
      change length l - j.val = length l - (j.val - 1 + 1)
      omega)

/-- Each step recovered by the native chain map retains exactly the two
owners of the selected pair, in the native history's order. -/
theorem physicalT3_taggedQuartic_chainPlacement_edge
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (v : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let S := v.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    let length (l : Fin 4) := G.dist (recv l) tag
    let place := physicalT3_taggedQuartic_chainPlacement a tag hlen v.1.property v.2 π
    let step := physicalT3_taggedQuartic_chainEdge a tag hlen v.1.property v.2 π
    ∀ s : Σ l : Fin 4, Fin (length l),
      s(a.blackVertex (jetKernelOneStepHistoryBlackEmbedding v.2.val (step s)),
        a.whiteVertex (jetKernelOneStepHistoryWhiteEmbedding v.2.val (step s))) =
      s(place (some s), place (physicalT3ReferenceChainParent (some s))) := by
  intro S G recv length place step s
  let ht := wickSpanningTrees_isTree v.1.property
  let pos := physicalT3_taggedQuartic_chainPosition a tag hlen v.1.property v.2 π
  let edge := Equiv.ofBijective (renormalizedAnchorParentEdge G ht.connected tag)
    (renormalizedAnchorParentEdge_bijective G ht tag)
  have he : physicalT3WickEdgeOrder S (step s) = edge (pos.symm s) := by
    change physicalT3WickEdgeOrder S
      ((physicalT3WickEdgeOrder S).symm (edge (pos.symm s))) = _
    exact Equiv.apply_symm_apply _ _
  have he' := congrArg Subtype.val he
  change s((S.toList.get (step s)).val.1,(S.toList.get (step s)).val.2) =
    s((pos.symm s).val, renormalizedAnchorParent G ht.connected tag (pos.symm s)) at he'
  have hp := physicalT3_taggedQuartic_chainPlacement_parent a tag hlen v.1.property v.2 π s
  rw [hp] at he'
  exact (jetKernelOneStep_history_embedding_endpoints S.toList _ _ v.2.val (Finset.mem_filter.mp v.2.property).2
    (step s)).trans he'

private def sigmaOwnerFibre {A : Type*} (B : A → Type*) (a : A) :
    {x : Σ i, B i // x.1 = a} ≃ B a where
  toFun x := x.property ▸ x.val.2
  invFun x := ⟨⟨a,x⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨a',x⟩,h⟩
    cases h
    rfl
  right_inv := fun _ => rfl

/-- Once the native occurrence map has recovered the owner of each
label, its remaining freedom consists exactly of the original
within-child permutations. -/
theorem physicalT3_chainChildSlots_existsUnique_of_owner {n : ℕ} {length : Fin 4 → ℕ}
    (place : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1))
    (slot : (Σ i : Fin (n+1), Fin (physicalT3ChainChildDegree place i + 2))
      ≃ PhysicalT3CorrectionPairSlots length)
    (howner : ∀ i, physicalT3ChainSlotOwner (slot i) = place.symm i.1) :
    ∃! p : Equiv.Perm (Fin 4) × ((Σ l : Fin 4, Fin (length l)) → Equiv.Perm (Fin 2)),
      physicalT3ChainChildSlots (place,p) = slot := by
  let A (v : PhysicalT3ReferenceChainVertex length) := Fin (v.elim 2 (fun _ => 0) + 2)
  let pos := Equiv.sigmaCongrLeft (β := A) place.symm
  let side := physicalT3ChainOwnerSlots length
  let e := (pos.symm.trans slot).trans side.symm
  have hside (x : Σ v, A v) : physicalT3ChainSlotOwner (side x) = x.1 := by
    obtain ⟨v,j⟩ := x
    cases v <;> rfl
  have he (x : Σ v, A v) : (e x).1 = x.1 := by
    have h₁ := hside (e x)
    have h₂ : side (e x) = slot (pos.symm x) := side.apply_symm_apply _
    exact h₁.symm.trans ((congrArg physicalT3ChainSlotOwner h₂).trans
      ((howner (pos.symm x)).trans (congrArg Sigma.fst (pos.apply_symm_apply x))))
  let restrict (v : PhysicalT3ReferenceChainVertex length) :=
    Equiv.subtypeEquiv (p := fun x : Σ i, A i => x.1 = v)
      (q := fun x : Σ i, A i => x.1 = v) e (fun x => by rw [he])
  let perms (v : PhysicalT3ReferenceChainVertex length) : Equiv.Perm (A v) :=
    (sigmaOwnerFibre A v).symm.trans ((restrict v).trans (sigmaOwnerFibre A v))
  have hright : Equiv.sigmaCongrRight perms = e := by
    apply Equiv.ext
    rintro ⟨v,j⟩
    have h := (sigmaOwnerFibre A v).symm_apply_apply (restrict v ⟨⟨v,j⟩,rfl⟩)
    exact congrArg Subtype.val h
  let p := (perms none, fun s => perms (some s))
  have hp : physicalT3ChainRolePerm (place,p) = perms := by
    funext v
    cases v <;> rfl
  have hps : physicalT3ChainChildSlots (place,p) = slot := by
    change pos.trans ((Equiv.sigmaCongrRight (physicalT3ChainRolePerm (place,p))).trans side) = _
    rw [hp, hright]
    apply Equiv.ext
    intro x
    change side (side.symm (slot (pos.symm (pos x)))) = slot x
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  refine ⟨p,hps,?_⟩
  intro p' hp'
  have hperm : physicalT3ChainRolePerm (place,p') = physicalT3ChainRolePerm (place,p) := by
    have heq : Equiv.sigmaCongrRight (physicalT3ChainRolePerm (place,p')) =
        Equiv.sigmaCongrRight (physicalT3ChainRolePerm (place,p)) := by
      apply Equiv.ext
      intro x
      apply side.injective
      have h := congrArg (fun f => f (pos.symm x)) (hp'.trans hps.symm)
      change side ((Equiv.sigmaCongrRight (physicalT3ChainRolePerm (place,p'))) (pos (pos.symm x))) =
        side ((Equiv.sigmaCongrRight (physicalT3ChainRolePerm (place,p))) (pos (pos.symm x))) at h
      simpa only [Equiv.apply_symm_apply] using h
    funext v
    apply Equiv.ext
    intro j
    exact eq_of_heq (Sigma.ext_iff.mp (congrArg (fun f => f ⟨v,j⟩) heq)).2
  exact Prod.ext (congrFun hperm none) (funext fun s => congrFun hperm (some s))

/-- On a saturated history the two native selected labels can be
simultaneously renumbered by their common chain edge. Together with
the original receiving permutation this renumbers all occurrences. -/
theorem physicalT3_chainGroupLabels_of_fullHistory
    {n r : ℕ} (history : ContractionHistory n r)
    (order : Fin r ≃ Fin n) (π : Equiv.Perm (Fin 4)) :
    ∃ (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n)),
      (∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i))) ∧
      (∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i))) ∧
      (∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (π i)) ∧
      (∀ i, σ (jetKernelOneStepHistoryBlackEmbedding history i) = order i ∧
        τ (jetKernelOneStepHistoryWhiteEmbedding history i) = order i) := by
  let B := jetKernelOneStepHistoryBlackEmbedding history
  let W := jetKernelOneStepHistoryWhiteEmbedding history
  have surj (f : Fin r ↪ Fin n) : Function.Surjective f := by
    have h : Function.Surjective (f ∘ order.symm) :=
      Finite.injective_iff_surjective.mp (f.injective.comp order.symm.injective)
    intro j
    obtain ⟨i,hi⟩ := h j
    exact ⟨order.symm i,hi⟩
  let b := Equiv.ofBijective B ⟨B.injective, surj B⟩
  let w := Equiv.ofBijective W ⟨W.injective, surj W⟩
  let σ := b.symm.trans order
  let τ := w.symm.trans order
  let block : Equiv.Perm (Fin (n+n)) := finSumFinEquiv.permCongr (σ.sumCongr τ)
  let e : Equiv.Perm (Fin (n+n+4)) := finSumFinEquiv.permCongr (block.sumCongr π)
  refine ⟨e,σ,τ,?_,?_,?_,fun i => ?_⟩
  · intro i
    change e (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inl (σ i))))
    simp only [e, block, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl]
  · intro i
    change e (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inr (τ i))))
    simp only [e, block, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr]
  · intro i
    change e (finSumFinEquiv (.inr i)) = finSumFinEquiv (.inr (π i))
    simp only [e, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  · change order (b.symm (b i)) = order i ∧ order (w.symm (w i)) = order i
    simp only [Equiv.symm_apply_apply, and_self]

/-- The direction of a colour-compatible selected pair is constant
along its chain and equals the colour of the original receiving slot.
At each quadratic child the incoming occurrence and the outgoing
occurrence are distinct labels of the same owner. -/
theorem physicalT3_chainEdgeColor_eq_receiving {ι : Type*}
    (length : Fin 4 → ℕ)
    (occ : Fin 4 ⊕ ((Σ l : Fin 4, Fin (length l)) × Bool) → ι)
    (color : ι → Bool) (owner : ι → PhysicalT3ReferenceChainVertex length)
    (forward : (Σ l : Fin 4, Fin (length l)) → Bool)
    (hinj : Function.Injective occ)
    (hcolor : ∀ s c, color (occ (.inr (s,c))) = c)
    (howner : ∀ s c, owner (occ (.inr (s,c))) =
      if c = forward s then physicalT3ReferenceChainParent (some s) else some s)
    (hrecv : ∀ l, owner (occ (.inl l)) = physicalT3ReferenceChainReceiving length l)
    (hquad : ∀ x y, owner x = owner y → owner x ≠ none → x ≠ y → color x ≠ color y) :
    ∀ s, forward s = color (occ (.inl s.1)) := by
  rintro ⟨l,j⟩
  have continuing (j : Fin (length l)) (hj : j.val+1 < length l) :
      forward ⟨l,j⟩ = forward ⟨l,⟨j.val+1,hj⟩⟩ := by
    let s : Σ l : Fin 4, Fin (length l) := ⟨l,j⟩
    let t : Σ l : Fin 4, Fin (length l) := ⟨l,⟨j.val+1,hj⟩⟩
    have hparent : physicalT3ReferenceChainParent (some t) = some s := by
      change (if _ then _ else _) = _
      rw [if_neg (Nat.succ_ne_zero j.val)]
      exact congrArg (fun k : Fin (length l) => some (⟨l,k⟩ : Σ l, Fin (length l)))
        (Fin.ext (Nat.add_sub_cancel _ _))
    let x := occ (.inr (s,!forward s))
    let y := occ (.inr (t,forward t))
    have hx : owner x = some s := by
      dsimp only [x]
      rw [howner]
      cases forward s <;> rfl
    have hy : owner y = some s := by
      dsimp only [y]
      rw [howner, if_pos rfl, hparent]
    have hne : x ≠ y := by
      intro he
      have hst : s = t := congrArg Prod.fst (Sum.inr.inj (hinj he))
      have hh := congrArg (fun u : Σ l : Fin 4, Fin (length l) => u.2.val) hst
      change j.val = j.val + 1 at hh
      omega
    have hd := hquad x y (hx.trans hy.symm) (by rw [hx]; exact Option.some_ne_none _) hne
    change color (occ (.inr (s,!forward s))) ≠ color (occ (.inr (t,forward t))) at hd
    rw [hcolor, hcolor] at hd
    change forward s = forward t
    by_contra h
    exact hd (Bool.not_eq_iff.mpr h)
  have terminal (j : Fin (length l)) (hj : length l = j.val+1) :
      forward ⟨l,j⟩ = color (occ (.inl l)) := by
    let s : Σ l : Fin 4, Fin (length l) := ⟨l,j⟩
    let x := occ (.inr (s,!forward s))
    let y := occ (.inl l)
    have hx : owner x = some s := by
      dsimp only [x]
      rw [howner]
      cases forward s <;> rfl
    have hy : owner y = some s := by
      dsimp only [y]
      rw [hrecv, physicalT3ReferenceChainReceiving, dif_pos (by omega : 0 < length l)]
      exact congrArg (fun k : Fin (length l) => some (⟨l,k⟩ : Σ l, Fin (length l)))
        (Fin.ext (by change length l - 1 = j.val; omega))
    have hne : x ≠ y := by
      intro he
      have h := hinj he
      cases h
    have hd := hquad x y (hx.trans hy.symm) (by rw [hx]; exact Option.some_ne_none _) hne
    change color (occ (.inr (s,!forward s))) ≠ color (occ (.inl l)) at hd
    rw [hcolor] at hd
    change forward s = color (occ (.inl l))
    by_contra h
    exact hd (Bool.not_eq_iff.mpr h)
  have aux (k : ℕ) (j : Fin (length l)) (hk : length l - j.val = k) :
      forward ⟨l,j⟩ = color (occ (.inl l)) := by
    induction k using Nat.strong_induction_on generalizing j with
    | h k ih =>
      have hj := j.isLt
      by_cases h : j.val+1 < length l
      · rw [continuing j h]
        exact ih (length l - (j.val+1)) (by omega) ⟨j.val+1,h⟩ rfl
      · exact terminal j (by omega)
  exact aux _ j rfl

/-- With the child placement fixed by the receiving paths, the actual
native occurrence words have exactly one set of within-child labels. -/
theorem physicalT3_chainChildOrder_existsUnique_of_groupedOwner {n : ℕ} {length : Fin 4 → ℕ}
    (place : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1)) (black : Fin 4 → Bool)
    (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (hlen : ∀ i, (a.words i).length = physicalT3ChainChildDegree place i+2)
    (e : Equiv.Perm (Fin (n+n+4)))
    (howner : ∀ j, a.owner j =
      place (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge (e j)))) :
    ∃! p : Equiv.Perm (Fin 4) × ((Σ l : Fin 4, Fin (length l)) → Equiv.Perm (Fin 2)),
      ∀ i j, e ((a.words i).get j) =
        physicalT3ChainChildOrder black edge (place,p) ⟨i, Fin.cast (hlen i) j⟩ := by
  let E := Equiv.ofBijective (fun j : Σ i, Fin (a.words i).length => (a.words j.1).get j.2)
    (firstTreeOccurrenceSlot_bijective a)
  let hcast := Equiv.sigmaCongrRight fun i => finCongr (hlen i)
  let grouped := physicalT3ChainGroupedSlots black edge
  let slot := hcast.symm.trans (E.trans (e.trans grouped))
  have h (i : Fin (n+1)) (j : Fin (a.words i).length) :
      slot ⟨i,Fin.cast (hlen i) j⟩ = grouped (e ((a.words i).get j)) := by
    change slot (hcast ⟨i,j⟩) = _
    change grouped (e (E (hcast.symm (hcast ⟨i,j⟩)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hs (k : Σ i : Fin (n+1), Fin (physicalT3ChainChildDegree place i + 2)) :
      physicalT3ChainSlotOwner (slot k) = place.symm k.1 := by
    obtain ⟨⟨i,j⟩,rfl⟩ := hcast.surjective k
    change physicalT3ChainSlotOwner (slot ⟨i,Fin.cast (hlen i) j⟩) = place.symm i
    rw [h]
    apply place.injective
    rw [Equiv.apply_symm_apply, ← howner]
    exact a.support i _ (List.get_mem ..)
  obtain ⟨p,hp,huniq⟩ := physicalT3_chainChildSlots_existsUnique_of_owner place slot hs
  refine ⟨p, fun i j => ?_, fun p' hp' => ?_⟩
  · change _ = grouped.symm (physicalT3ChainChildSlots (place,p) ⟨i,Fin.cast (hlen i) j⟩)
    rw [hp,h,Equiv.symm_apply_apply]
  · apply huniq
    apply Equiv.ext
    intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := hcast.surjective k
    change physicalT3ChainChildSlots (place,p') ⟨i,Fin.cast (hlen i) j⟩ =
      slot ⟨i,Fin.cast (hlen i) j⟩
    rw [h]
    let k := (⟨i,Fin.cast (hlen i) j⟩ : Σ i : Fin (n+1), Fin (physicalT3ChainChildDegree place i + 2))
    have he := congrArg grouped (hp' i j)
    change grouped (e ((a.words i).get j)) = grouped (grouped.symm (physicalT3ChainChildSlots (place,p') k)) at he
    exact ((grouped.apply_symm_apply _).symm.trans he.symm)

private theorem referenceParent_iterate_some {length : Fin 4 → ℕ}
    (l : Fin 4) (j : Fin (length l)) (k : ℕ) (hk : k ≤ j.val) :
    (physicalT3ReferenceChainParent^[k]) (some ⟨l,j⟩) =
      some (⟨l,⟨j.val-k,by omega⟩⟩ : Σ l, Fin (length l)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), physicalT3ReferenceChainParent]
    have h : j.val-k ≠ 0 := by omega
    rw [if_neg h]
    exact congrArg (fun p : Fin (length l) => some (⟨l,p⟩ : Σ l, Fin (length l)))
      (Fin.ext (by change j.val-k-1 = j.val-(k+1); omega))

/-- The native position readback returns the original reference placement
as soon as the selected tree has its reference parent and receiving
owners. This compares maps on the child labels independently of sites. -/
theorem physicalT3_taggedQuartic_chainPlacement_eq_of_referenceParent
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (π : Equiv.Perm (Fin 4)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
      (fun e => e.1.2) S
    let recv (l : Fin 4) := a.owner (Fin.natAdd (q+q) (π.symm l))
    let length (l : Fin 4) := G.dist (recv l) tag
    ∀ label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1),
      label none = tag →
      (∀ l, label (physicalT3ReferenceChainReceiving length l) = recv l) →
      (∀ v : {v : Fin (n+1) // v ≠ tag},
        renormalizedAnchorParent G (wickSpanningTrees_isTree hS).connected tag v =
          label (physicalT3ReferenceChainParent (label.symm v.val))) →
      physicalT3_taggedQuartic_chainPlacement a tag hlen hS h π = label := by
  intro G recv length label htag hrecv hpar
  let parent (v : Fin (n+1)) :=
    if hv : v ≠ tag then
      renormalizedAnchorParent G (wickSpanningTrees_isTree hS).connected tag ⟨v,hv⟩
    else tag
  have hconj : Function.Semiconj label physicalT3ReferenceChainParent parent := by
    intro v
    cases v with
    | none =>
      change label none = parent (label none)
      rw [htag]
      simp [parent]
    | some s =>
      have hv : label (some s) ≠ tag := fun h => Option.some_ne_none s
        (label.injective (h.trans htag.symm))
      change _ = parent (label (some s))
      have hp := hpar ⟨label (some s),hv⟩
      rw [show parent (label (some s)) = renormalizedAnchorParent G
        (wickSpanningTrees_isTree hS).connected tag ⟨label (some s),hv⟩ from dif_pos hv]
      exact (hp.trans (congrArg (label ∘ physicalT3ReferenceChainParent)
        (label.symm_apply_apply (some s)))).symm
  apply Equiv.ext
  rintro (_ | ⟨l,j⟩)
  · exact htag.symm
  · change ((physicalT3_taggedQuartic_chainPosition a tag hlen hS h π).symm ⟨l,j⟩).val =
      label (some ⟨l,j⟩)
    rw [physicalT3_taggedQuartic_chainPosition_symm_apply]
    let k := length l - (j.val+1)
    have hr : (parent^[k]) (recv l) = label
        ((physicalT3ReferenceChainParent^[k]) (physicalT3ReferenceChainReceiving length l)) := by
      rw [← hrecv]
      exact ((hconj.iterate_right k) (physicalT3ReferenceChainReceiving length l)).symm
    refine hr.trans (congrArg label ?_)
    have hj : j.val < length l := j.isLt
    rw [physicalT3ReferenceChainReceiving, dif_pos (by omega : 0 < length l)]
    have hk : k ≤ length l - 1 := by dsimp only [k]; omega
    rw [referenceParent_iterate_some l _ k hk]
    exact congrArg (fun p : Fin (length l) => some (⟨l,p⟩ : Σ l, Fin (length l)))
      (Fin.ext (by change length l - 1 - k = j.val; dsimp only [k]; omega))

end TiltedIsing.Impl.RG.Packet3
