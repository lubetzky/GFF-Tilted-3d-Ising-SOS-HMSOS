-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkKernelTerms
public import TiltedIsing.Impl.RG.TorusFirstTreesChangingCarrierTannery
import Mathlib.Tactic

/-! # The common finite input chart at fixed external legs -/

public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG
open Lozenge

/-- Forget the universal membership proof on torus free-source edges. -/
noncomputable def torusFirstTreesForgetFullInputs {T : RGTorusShape}
    (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T Finset.univ)) :
    FirstTreeInputTupleIndex (RGTorusPattern T ⊕ RGTorusEdgeOrbit T) :=
  ⟨i.1, fun j => (i.2 j).map id Subtype.val⟩

private theorem forgetFullInputs_injective (T : RGTorusShape) :
    Function.Injective (@torusFirstTreesForgetFullInputs T) := by
  let lift (i : FirstTreeInputTupleIndex (RGTorusPattern T ⊕ RGTorusEdgeOrbit T)) :
      FirstTreeInputTupleIndex (TorusFirstTreesInput T Finset.univ) :=
    ⟨i.1, fun j => (i.2 j).map id (fun e => ⟨e, Finset.mem_univ _⟩)⟩
  apply Function.LeftInverse.injective (g := lift)
  intro i
  change (⟨i.1, _⟩ : FirstTreeInputTupleIndex (TorusFirstTreesInput T Finset.univ)) = i
  congr 1
  funext j
  change (Sum.map id (fun (e : RGTorusEdgeOrbit T) =>
    (⟨e, Finset.mem_univ e⟩ : ↥(Finset.univ : Finset (RGTorusEdgeOrbit T)))))
      (Sum.map id Subtype.val (i.2 j)) = i.2 j
  cases i.2 j <;> rfl

theorem torusFirstTrees_forget_projectFullInputs {T : RGTorusShape} {root : Bool} {rootCoord : HexCoord}
    (i : TorusFirstTreesPlanarRootedIndex root rootCoord) (H : Finset HexVertex)
    (hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (i.positions H : Set HexCoord)) :
    torusFirstTreesForgetFullInputs (i.projectFullInputs H T hi) = i.projectInputs H T hi := by
  unfold torusFirstTreesForgetFullInputs TorusFirstTreesPlanarRootedIndex.projectFullInputs
  congr 1
  funext j
  let p := (i.projectInputs H T hi).2 j
  change Sum.map id Subtype.val (p.map id (fun e : RGTorusEdgeOrbit T =>
    (⟨e, Finset.mem_univ e⟩ : ↥(Finset.univ : Finset (RGTorusEdgeOrbit T))))) = p
  cases p <;> rfl

/-- Hold the external support fixed while the common input chart grows. -/
@[expose] def torusFirstTreesFixedOutputIndex {b : Bool} {z : HexCoord} (Z : Finset HexVertex)
    (hb : (z,b) ∈ Z) (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :
    TorusFirstTreesPlanarRootedIndex b z :=
  ⟨i,Z,hb⟩

/-- Every bounded tuple contributing to fixed rooted external legs is
in a single finite common input chart. Enlarging that chart preserves
the covering property and gives injective projection on all its inputs. -/
theorem torusFirstTrees_fixedOutputCover_eventually
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    {b : Bool} {z : HexCoord} (Z : Finset HexVertex) (hZ : (z,b) ∈ Z) (H : Finset HexVertex)
    (R : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ S : Finset (FirstTreeInputTupleIndex TorusFirstTreesPlanarInput),
      ∀ W : Finset (FirstTreeInputTupleIndex TorusFirstTreesPlanarInput), ∀ hSW : S ⊆ W,
        ∀ᶠ n : ℕ in atTop,
        let Γ := rgPeriodLattice (T n).basis
        let mk := torusFirstTreesFixedOutputIndex Z hZ
        ∃ hi : ∀ i : ↥W, Set.InjOn (QuotientAddGroup.mk' Γ) ((mk i.val).positions H : Set HexCoord),
        ∃ e : ↥W ↪ FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ),
          (∀ i, e i = (mk i.val).projectFullInputs H (T n) (hi i)) ∧
          ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex Γ)
            (i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ))
            (U : Finset (Fin (2*d))),
            U.image out = Z.image (quotientHex Γ) →
            (∑ j, (torusFirstTreesInputSupport (i.2 j)).card) < R →
            torusFirstTreesQuotientTreeLength Γ Prod.fst
              ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out) < L →
            i ∈ torusFirstTreesImageInChart S W hSW e := by
  obtain ⟨B,hB⟩ := torusFirstTrees_actualTruncation_eventually_covered A T hT hscale (rootCoord := z) b H R L hL
  let S := (B.filter fun i => i.output = Z).image (fun i => i.inputs)
  refine ⟨S,?_⟩
  intro W hSW
  let mk := torusFirstTreesFixedOutputIndex Z hZ
  let C := Z.image Prod.fst ∪ (B.biUnion fun i => i.output.image Prod.fst)
  filter_upwards [hB, torusFirstTrees_finiteRootedIndex_eventually_embeds A T hT hscale (W.image mk) H,
    torusFirstTrees_eventually_injective_planarPositions
      (torusFirstTreesAdmissibleTorusFamily A T hT hscale) C] with n hBn hWn hCn
  intro Γ mk'
  obtain ⟨hiB,_,cover⟩ := hBn
  obtain ⟨hiW,hinjW⟩ := hWn
  let into (i : ↥W) : ↥(W.image mk) := ⟨mk i.val,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  let hi (i : ↥W) := hiW (into i).val (into i).property
  let e : ↥W ↪ FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ) :=
    ⟨fun i => (mk i.val).projectFullInputs H (T n) (hi i), by
      intro i j he
      have hp := congrArg torusFirstTreesForgetFullInputs he
      rw [torusFirstTrees_forget_projectFullInputs,torusFirstTrees_forget_projectFullInputs] at hp
      have hc : into i = into j := hinjW (Prod.ext hp rfl)
      exact Subtype.ext (congrArg (fun v : ↥(W.image mk) => v.val.inputs) hc)⟩
  refine ⟨hi,e,fun _ => rfl,?_⟩
  intro d out i U hout hsize ht
  have hr : out.symm (quotientHex Γ (z,b)) ∈ U := by
    have hm : quotientHex Γ (z,b) ∈ U.image out := by
      rw [hout]
      exact Finset.mem_image.mpr ⟨(z,b),hZ,rfl⟩
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    rw [← he,out.symm_apply_apply]
    exact hj
  obtain ⟨p,hp⟩ := cover Finset.univ d out i U hr hsize ht
  have hproj : p.val.output.image (quotientHex Γ) = Z.image (quotientHex Γ) :=
    (congrArg Prod.snd hp).trans hout
  have hqi : Set.InjOn (quotientHex Γ) (↑(p.val.output ∪ Z) : Set HexVertex) := by
    have hmem {v : HexVertex} (hv : v ∈ p.val.output ∪ Z) : v.1 ∈ C := by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p.val,p.property,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
    intro v hv w hw hvw
    exact Prod.ext (hCn (hmem hv) (hmem hw) (congrArg Prod.fst hvw))
      ((quotientHex_eq_iff Γ _ _).mp hvw).2
  have hpZ : p.val.output = Z :=
    (Finset.image_eq_image_iff_of_injOn hqi Finset.subset_union_left Finset.subset_union_right).mp hproj
  have hmem : p.val.inputs ∈ S :=
    Finset.mem_image.mpr ⟨p.val,Finset.mem_filter.mpr ⟨p.property,hpZ⟩,rfl⟩
  have hm' (q : TorusFirstTreesPlanarRootedIndex b z) (hq : q.output = Z) :
      mk q.inputs = q := by
    cases q with
    | mk j V hV =>
      change V = Z at hq
      subst V
      rfl
  have hm := hm' p.val hpZ
  unfold torusFirstTreesImageInChart
  apply Finset.mem_map.mpr
  refine ⟨⟨p.val.inputs,hmem⟩, Finset.mem_attach _ _, ?_⟩
  apply forgetFullInputs_injective (T n)
  change torusFirstTreesForgetFullInputs
    ((mk p.val.inputs).projectFullInputs H (T n) _) = torusFirstTreesForgetFullInputs i
  rw [torusFirstTrees_forget_projectFullInputs]
  have hpi := congrArg Prod.fst hp
  simpa only [TorusFirstTreesPlanarRootedIndex.project, hm, torusFirstTreesForgetFullInputs] using hpi

end TiltedIsing.Impl.RG
