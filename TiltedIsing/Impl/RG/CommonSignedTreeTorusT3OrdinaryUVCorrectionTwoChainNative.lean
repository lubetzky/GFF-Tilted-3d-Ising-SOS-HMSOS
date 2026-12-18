-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainOwners
import Mathlib.Tactic

/-! # Realization of the two-compensator orders as native correction rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem correctionEdgeOrder {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (edge : Fin q → ForestPair V) (he : Function.Injective edge) :
    let S := Finset.univ.image edge
    ∃ ρ : Fin S.toList.length ≃ Fin q, ∀ i, edge (ρ i) = S.toList.get i := by
  intro S
  have h (i : Fin S.toList.length) : ∃ k : Fin q, edge k = S.toList.get i := by
    have hi := Finset.mem_toList.mp (List.get_mem S.toList i)
    change S.toList.get i ∈ Finset.univ.image edge at hi
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
    exact ⟨k, hk⟩
  choose p hp using h
  have hi : Function.Injective p := by
    intro i j hij
    exact S.nodup_toList.injective_get ((hp i).symm.trans ((congrArg edge hij).trans (hp j)))
  have hs : Function.Surjective p := by
    intro i
    have hi : edge i ∈ S.toList :=
      Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
    exact ⟨j, he ((hp j).trans hj)⟩
  exact ⟨Equiv.ofBijective p ⟨hi,hs⟩, hp⟩

private theorem whiteTwoCompensatorNativeHistory
    {q t : ℕ} (hq : q = 2) (a : GaussianOccurrenceFamily (Fin 3) (q+q+t))
    (role : Equiv.Perm (Fin 3)) (σ τ : Fin q ≃ Fin 2)
    (hb : ∀ i, a.blackVertex i =
      role.symm (whiteTwoCompensatorReferenceOwner (Fin.castAdd 4 (Fin.castAdd 2 (σ i)))))
    (hw : ∀ i, a.whiteVertex i =
      role.symm (whiteTwoCompensatorReferenceOwner (Fin.castAdd 4 (Fin.natAdd 2 (τ i))))) :
    ∃ H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
      H.1.val = firstTreeEdgeSetRelabel role.symm whiteTwoCompensatorEdges := by
  subst q
  let first : ForestPair (Fin 3) := ⟨(0,1), by decide⟩
  let next : ForestPair (Fin 3) := ⟨(1,2), by decide⟩
  let edge (i : Fin 2) := firstTreePairRelabel role.symm (if i = 0 then first else next)
  let S := firstTreeEdgeSetRelabel role.symm whiteTwoCompensatorEdges
  have hS : S ∈ wickSpanningTrees := physicalT3_whiteTwoCompensatorEdges_mem role.symm
  have hset : S = Finset.univ.image edge := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0,1} by decide]
    simp [S, edge, first, next, firstTreeEdgeSetRelabel, whiteTwoCompensatorEdges]
  have hi : Function.Injective edge := by
    intro i j hij
    have h := (firstTreePairRelabelEquiv role.symm).injective hij
    have hne : first ≠ next := by decide
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne (by simpa using h)).elim
    · exact (hne (by simpa using h.symm)).elim
    · rfl
  have hOrder : ∃ η : Fin S.toList.length ≃ Fin 2, ∀ i, edge (η i) = S.toList.get i := by
    rw [hset]
    exact correctionEdgeOrder edge hi
  obtain ⟨η,hη⟩ := hOrder
  have hs : S.toList.length = 2 := by simpa using wickSpanningTrees_card hS
  let ρ : Equiv.Perm (Fin 2) := (finCongr hs.symm).trans η
  have hedge (i : Fin S.toList.length) :
      s(a.blackVertex (σ.symm (ρ (Fin.cast hs i))), a.whiteVertex (τ.symm (ρ (Fin.cast hs i)))) =
        s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
    have hρ : ρ (Fin.cast hs i) = η i := congrArg η (Fin.ext rfl)
    rw [hρ, hb, hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hη]
    change _ = s((edge (η i)).1.1, (edge (η i)).1.2)
    unfold edge
    rw [firstTreePairRelabel_endpoints, Sym2.map_mk]
    generalize η i = k
    fin_cases k <;> simp [first, next, whiteTwoCompensatorReferenceOwner, Sym2.eq_swap]
  obtain ⟨h, hc, _, _, _, _⟩ :=
    physicalT3_fullCorrectionHistory_of_edges S.toList hs a.blackVertex a.whiteVertex
      (0 : Matrix (Fin 2) (Fin 2) ℂ) σ.symm τ.symm ρ hedge
  exact ⟨⟨⟨S,hS⟩, ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩⟩, rfl⟩

/-- When the native slots have been assigned their original labels, the
two prescribed black-white pairs give an eligible BBF history on the
placed three-child path. -/
theorem physicalT3_whiteTwoCompensatorHistory_of_labels {q t : ℕ} (hq : q = 2)
    (a : GaussianOccurrenceFamily (Fin 3) (q+q+t))
    (k : WhiteTwoCompensatorOrder) (e : Fin (q+q+t) ≃ Fin 8)
    (σ τ : Fin q ≃ Fin 2)
    (ho : ∀ j, a.owner j = ((whiteTwoCompensatorOrderedSlots k).symm (e j)).1)
    (hσ : ∀ i, e (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd 2 (σ i)))
    (hτ : ∀ i, e (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd 2 (τ i))) :
    ∃ H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
      H.1.val = firstTreeEdgeSetRelabel
        (whiteTwoCompensatorChildRole k.1 k.2.1).symm whiteTwoCompensatorEdges := by
  apply whiteTwoCompensatorNativeHistory hq a (whiteTwoCompensatorChildRole k.1 k.2.1) σ τ
  · intro i
    let j := Fin.castAdd t (Fin.castAdd q i)
    let l := Fin.castAdd 4 (Fin.castAdd 2 (σ i))
    change a.owner j = _
    have hl : e j = l := hσ i
    exact (ho j).trans ((congrArg (fun x : Fin 8 => ((whiteTwoCompensatorOrderedSlots k).symm x).1) hl).trans
      (physicalT3_whiteTwoCompensatorOrderedSlots_owner k l))
  · intro i
    let j := Fin.castAdd t (Fin.natAdd q i)
    let l := Fin.castAdd 4 (Fin.natAdd 2 (τ i))
    change a.owner j = _
    have hl : e j = l := hτ i
    exact (ho j).trans ((congrArg (fun x : Fin 8 => ((whiteTwoCompensatorOrderedSlots k).symm x).1) hl).trans
      (physicalT3_whiteTwoCompensatorOrderedSlots_owner k l))

end TiltedIsing.Impl.RG.Packet3
