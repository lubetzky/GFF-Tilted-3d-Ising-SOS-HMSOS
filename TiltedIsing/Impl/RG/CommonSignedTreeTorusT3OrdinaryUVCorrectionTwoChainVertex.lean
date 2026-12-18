-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainOwners
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainNative
import Mathlib.Tactic

/-! # The native two-link covariance product and Wick sign -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

private theorem whiteTwoCompensatorEdgeEnumeration
    {t : ℕ} (a : GaussianOccurrenceFamily (Fin 3) (2+2+t))
    (role : Equiv.Perm (Fin 3)) (σ τ : Equiv.Perm (Fin 2))
    (hb : ∀ i, a.blackVertex i =
      role.symm (whiteTwoCompensatorReferenceOwner (Fin.castAdd 4 (Fin.castAdd 2 (σ i)))))
    (hw : ∀ i, a.whiteVertex i =
      role.symm (whiteTwoCompensatorReferenceOwner (Fin.castAdd 4 (Fin.natAdd 2 (τ i))))) :
    let S := firstTreeEdgeSetRelabel role.symm whiteTwoCompensatorEdges
    ∃ (hs : S.toList.length = 2) (ρ : Equiv.Perm (Fin 2)),
      ∀ i : Fin S.toList.length,
        s(a.blackVertex (σ.symm (ρ (Fin.cast hs i))),
          a.whiteVertex (τ.symm (ρ (Fin.cast hs i)))) =
          s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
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
  exact ⟨hs, ρ, hedge⟩

/-- The native two-link vertex carries the two prescribed covariances
and the sign of its concatenated original labels. -/
theorem physicalT3_whiteTwoCompensatorVertex_of_labels {q t : ℕ}
    (hq : q = 2) (ht : t = 4) (a : GaussianOccurrenceFamily (Fin 3) (q+q+t))
    (k : WhiteTwoCompensatorOrder) (e : Fin (q+q+t) ≃ Fin 8)
    (σ τ : Fin q ≃ Fin 2) (π : Fin t ≃ Fin 4)
    (ho : ∀ j, a.owner j = ((whiteTwoCompensatorOrderedSlots k).symm (e j)).1)
    (hσ : ∀ i, e (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd 4 (Fin.castAdd 2 (σ i)))
    (hτ : ∀ i, e (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd 4 (Fin.natAdd 2 (τ i)))
    (hπ : ∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd 4 (π i))
    (hlen : ∀ i, (a.words i).length =
      if i = (whiteTwoCompensatorChildRole k.1 k.2.1).symm 0 then 4 else 2)
    (hc : List.ofFn (e ∘ gaussianOccurrencePermutation _ a.partition) =
      List.ofFn (whiteTwoCompensatorOrder k))
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 8 → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
    let z (i : Fin (q+q)) := full (e (Fin.castAdd t i))
    let ext (i : Fin t) := full (Fin.natAdd 4 (Fin.cast ht i))
    z ∈ F.internal q →
    ∃ v : PhysicalT3ProductionVertex a [] (F.internal q),
      v.2.2.2.1.val = firstTreeEdgeSetRelabel
        (whiteTwoCompensatorChildRole k.1 k.2.1).symm whiteTwoCompensatorEdges ∧
      v.2.1.trans (finCongr ht) = π ∧
      (∀ i j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
        full (e ((a.words i).get j))) ∧
      physicalT3PlaneVertexFactor g v =
        (((whiteTwoCompensatorOrder k).sign : ℂ) * pairNormalization 2) *
          (g (full 0) (full 2) * g (full 1) (full 3)) / 576 := by
  subst q
  subst t
  intro z ext hz
  let role := whiteTwoCompensatorChildRole k.1 k.2.1
  have hb (i : Fin 2) : a.blackVertex i =
      role.symm (whiteTwoCompensatorReferenceOwner (Fin.castAdd 4 (Fin.castAdd 2 (σ i)))) := by
    let j := Fin.castAdd 4 (Fin.castAdd 2 i)
    let l := Fin.castAdd 4 (Fin.castAdd 2 (σ i))
    change a.owner j = _
    have hl : e j = l := hσ i
    exact (ho j).trans ((congrArg (fun x : Fin 8 => ((whiteTwoCompensatorOrderedSlots k).symm x).1) hl).trans
      (physicalT3_whiteTwoCompensatorOrderedSlots_owner k l))
  have hw (i : Fin 2) : a.whiteVertex i =
      role.symm (whiteTwoCompensatorReferenceOwner (Fin.castAdd 4 (Fin.natAdd 2 (τ i)))) := by
    let j := Fin.castAdd 4 (Fin.natAdd 2 i)
    let l := Fin.castAdd 4 (Fin.natAdd 2 (τ i))
    change a.owner j = _
    have hl : e j = l := hτ i
    exact (ho j).trans ((congrArg (fun x : Fin 8 => ((whiteTwoCompensatorOrderedSlots k).symm x).1) hl).trans
      (physicalT3_whiteTwoCompensatorOrderedSlots_owner k l))

  obtain ⟨hs, ρ, hedge⟩ := whiteTwoCompensatorEdgeEnumeration a role σ τ hb hw
  obtain ⟨v, hπv, _, hS, hword, hv⟩ := physicalT3_fullCorrectionVertex_of_edges a (role.symm 0)
    hlen F full g e σ τ π hσ hτ hπ _ (physicalT3_whiteTwoCompensatorEdges_mem role.symm)
    hs ρ hedge hz
  refine ⟨v, hS, ?_, hword, ?_⟩
  · apply Equiv.ext
    intro i
    exact congrArg (fun f : Equiv.Perm (Fin 4) => f i) hπv
  · have he : e * gaussianOccurrencePermutation _ a.partition = whiteTwoCompensatorOrder k :=
      Equiv.ext (congrFun (List.ofFn_injective hc))
    rw [hv, he, Fin.prod_univ_two]
    norm_num [Nat.factorial]
    ring

end TiltedIsing.Impl.RG.Packet3
