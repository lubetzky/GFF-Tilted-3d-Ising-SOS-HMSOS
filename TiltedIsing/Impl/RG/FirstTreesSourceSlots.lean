-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
public import TiltedIsing.Impl.RG.FirstTreesPatchWords
import Mathlib.Tactic

/-! # Physical labels for the source's original paired-edge words

Lemma 4.2 [`lem:pattern-algebra`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The source edge order is transported
to the local complete-vertex carrier without changing that order.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Original physical position of an untransformed row or column. -/
def firstTreeOriginalSlotPosition {n t : ℕ} (S : SelectedPatchSupport n t)
    (x : Fin n × Bool) : HexVertex :=
  if x.2 then (selectedPatchFourierCoord (-S.white x.1),false)
  else (selectedPatchFourierCoord (-S.black x.1),true)

theorem firstTreeOriginalSlotPosition_mem {n t : ℕ} (S : SelectedPatchSupport n t)
    (x : Fin n × Bool) : firstTreeOriginalSlotPosition S x ∈ firstTreePatchSupport S := by
  unfold firstTreeOriginalSlotPosition firstTreePatchSupport
  split_ifs
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨x.1,Finset.mem_univ _,rfl⟩
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨x.1,Finset.mem_univ _,rfl⟩

private theorem coord_inj : Function.Injective (fun x : HexCoord => selectedPatchFourierCoord (-x)) := by
  intro x y h
  simpa [selectedPatchFourierCoord,Prod.ext_iff] using h

theorem firstTreeOriginalSlotPosition_injective {n t : ℕ} (S : SelectedPatchSupport n t) :
    Function.Injective (firstTreeOriginalSlotPosition S) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c
  · have he := congrArg Prod.fst h
    have hi : i = j := S.black_injective (coord_inj he)
    subst j
    rfl
  · have he := congrArg Prod.snd h
    simp [firstTreeOriginalSlotPosition] at he
  · have he := congrArg Prod.snd h
    simp [firstTreeOriginalSlotPosition] at he
  · have he := congrArg Prod.fst h
    have hi : i = j := S.white_injective (coord_inj he)
    subst j
    rfl

/-- Exact finite physical occurrence carrier for one complete input. -/
noncomputable def firstTreeOriginalSlotEquiv {n t : ℕ} (S : SelectedPatchSupport n t) :
    (Fin n × Bool) ≃ {x // x ∈ firstTreePatchSupport S} :=
  Equiv.ofBijective (fun x => ⟨firstTreeOriginalSlotPosition S x,firstTreeOriginalSlotPosition_mem S x⟩)
    ⟨fun x y h => firstTreeOriginalSlotPosition_injective S (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      rcases Finset.mem_union.mp hx with hb | hw
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
        exact ⟨(i,false),Subtype.ext hi⟩
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
        exact ⟨(i,true),Subtype.ext hi⟩⟩

/-- The source's actual paired-edge word on the complete local labels
of the selected matrix. The transport preserves its paired-edge order.
-/
noncomputable def firstTreeCanonicalSourceWord (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) :
    List (Fin (firstTreeCanonicalInputData L T p).1 × Bool) :=
  List.ofFn (fun i : Fin (firstTreePlanarSourceWord p.1).length =>
    (firstTreeOriginalSlotEquiv (firstTreeCanonicalInputData L T p).2.2).symm
      ⟨firstTreePatchVertexEquiv ((firstTreePlanarSourceWord p.1).get i),by
        rw [firstTreeCanonicalInputData_support]
        exact Finset.mem_image.mpr ⟨_,firstTreePlanarWord_mem_support _ _
          (firstTreePlanarSourceWord_mem_support _ _ (List.get_mem _ _)),rfl⟩⟩)

theorem firstTreeCanonicalSourceWord_nodup (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) :
    (firstTreeCanonicalSourceWord L T p).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j he
  apply (firstTreePlanarSourceWord_nodup p.1).injective_get
  apply firstTreePatchVertexEquiv.injective
  exact congrArg Subtype.val ((firstTreeOriginalSlotEquiv
    (firstTreeCanonicalInputData L T p).2.2).symm.injective he)

theorem firstTreeCanonicalSourceWord_length (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) :
    (firstTreeCanonicalSourceWord L T p).length = 2*(firstTreeCanonicalInputData L T p).1 := by
  rw [firstTreeCanonicalSourceWord,List.length_ofFn,firstTreePlanarSourceWord_length,
    firstTreeCanonicalInputData_size]

/-- Every source occurrence appears once, so the original paired word
is a permutation of the white block followed by the black block. -/
theorem firstTreeCanonicalSourceWord_perm (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) :
    (firstTreeCanonicalSourceWord L T p).Perm
      (List.ofFn (fun i : Fin (firstTreeCanonicalInputData L T p).1 => (i,true)) ++
        List.ofFn (fun i : Fin (firstTreeCanonicalInputData L T p).1 => (i,false))) := by
  have hnodup := firstTreeCanonicalSourceWord_nodup L T p
  have hall : (firstTreeCanonicalSourceWord L T p).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnodup,firstTreeCanonicalSourceWord_length]
    simp [Fintype.card_prod,mul_comm]
  have hright : (List.ofFn (fun i : Fin (firstTreeCanonicalInputData L T p).1 => (i,true)) ++
        List.ofFn (fun i : Fin (firstTreeCanonicalInputData L T p).1 => (i,false))).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_ofFn_ofInjective (fun i j h => congrArg Prod.fst h),
      List.nodup_ofFn_ofInjective (fun i j h => congrArg Prod.fst h),?_⟩
    intro x hx y hy he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    have := congrArg Prod.snd he
    simp at this
  apply List.perm_ext_iff_of_nodup hnodup hright |>.mpr
  rintro ⟨i,b⟩
  have hl : (i,b) ∈ firstTreeCanonicalSourceWord L T p := by
    apply List.mem_toFinset.mp
    rw [hall]
    exact Finset.mem_univ _
  cases b <;> simp [hl]

end TiltedIsing.Impl.RG
