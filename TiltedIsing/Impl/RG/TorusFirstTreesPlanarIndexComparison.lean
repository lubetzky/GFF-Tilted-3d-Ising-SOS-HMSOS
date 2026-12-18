-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarChartCumulant
public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign
import Mathlib.Tactic

/-! # Exact planar coefficients on the common physical input index -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Dimers

/-- A free-source dimer in the common index decoded to its physical
black coordinate and orientation. -/
noncomputable def TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge
    (e : TorusFirstTreesPlanarSourceEdge) : FirstSourceEdge :=
  (e.val.1.1,edgeOrientation e.val.1 e.val.2)

private theorem sourceEdge_decode (e : TorusFirstTreesPlanarSourceEdge) :
    (blackVertex e.toFirstSourceEdge.1,
      whiteVertex (honeycombNeighborCoord e.toFirstSourceEdge.1 e.toFirstSourceEdge.2)) = e.val := by
  have hB : blackVertex e.val.1.1 = e.val.1 :=
    Prod.ext rfl e.property.2.symm
  have hW := lozengeNeighbor_edgeOrientation e.property.1
  rw [← hB] at hW
  exact Prod.ext hB (by simpa [TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge,lozengeNeighbor,hB,e.property.2] using hW)

/-- Give an original physical input the corresponding planar combined
label. The thin/fat tag affects its scalar splitting only. -/
noncomputable def TorusFirstTreesPlanarInput.combined
    (p : TorusFirstTreesPlanarInput) (fat : Bool) : FirstSourceCombinedInput :=
  p.elim (fun P => .inl (P,fat)) (fun e => .inr (TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge e))

private theorem combined_support (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : TorusFirstTreesPlanarInput) (fat : Bool) :
    firstTreePatchSupport (firstSourceCombinedData L M (p.combined fat)).2.2 =
      p.support.image firstTreePatchVertexEquiv := by
  cases p with
  | inl P => exact firstTreeCanonicalInputData_support L M (P,fat)
  | inr e =>
    have hb := congrArg Prod.fst (sourceEdge_decode e)
    have hw := congrArg Prod.snd (sourceEdge_decode e)
    change firstTreePatchSupport (firstSourceFreePatch (TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge e)) =
      ({e.val.1,e.val.2} : Finset HexVertex).image firstTreePatchVertexEquiv
    rw [firstSourceFreePatch_support]
    unfold firstSourceFreeSupport
    dsimp only at hb hw
    rw [hb,hw]

/-- The selected planar data carry exactly the complete original
monomial; the choice of thin/fat label and auxiliary matching disappears
from the untransformed paired product. -/
theorem torusFirstTrees_planarCombinedProduct_eq_pairs {M' : Type*}
    [AddCommGroup M'] [Module ℂ M'] (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : TorusFirstTreesPlanarInput) (fat : Bool) (V : HexVertex → M') :
    let e := (firstSourceCombinedData L M (p.combined fat)).2.2
    ((firstSourceCombinedWord L M (p.combined fat)).map (fun x => ExteriorAlgebra.ι ℂ
      (V (firstTreePatchVertexEquiv.symm (firstTreeOriginalSlotPosition e x))))).prod =
      (p.edges.toList.map (fun a => ExteriorAlgebra.ι ℂ (V a.2) * ExteriorAlgebra.ι ℂ (V a.1))).prod := by
  intro e
  have h := torusFirstTrees_combinedWord_map_positions L M (p.combined fat)
  have hmap := congrArg (fun w : List HexVertex => (w.map (fun x => ExteriorAlgebra.ι ℂ (V x))).prod) h
  simp only [List.map_map,Function.comp_def] at hmap
  refine hmap.trans ?_
  cases p with
  | inl P => exact torusFirstTrees_planarSourceProduct_eq_pairs P V
  | inr a =>
    have hb := congrArg Prod.fst (sourceEdge_decode a)
    have hw := congrArg Prod.snd (sourceEdge_decode a)
    simp only [TorusFirstTreesPlanarInput.combined,Sum.elim_inr,
      TorusFirstTreesPlanarInput.edges,Finset.toList_singleton,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    dsimp only at hb hw
    rw [hb,hw]

set_option backward.isDefEq.respectTransparency false in
/-- The actual planar cumulant with the complete original coefficients
is the signed limit piece on the common input index. A field-degree
weight is carried by the spatial legs throughout this identity. -/
theorem torusFirstTrees_planarCombinedCumulant_eq_signedChart {r d : ℕ}
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile) (c : ℝ)
    (site : Fin d → HexCoord) (C : Finset HexCoord)
    (p : Fin (r+1) → TorusFirstTreesPlanarInput) (fat : Fin (r+1) → Bool)
    (hs : ∀ v, (p v).support.image Prod.fst ⊆ C) (coef : Fin (r+1) → ℂ) :
    let R := torusFirstStepModeCoordinates
    let ix := torusFirstTreesChartCoordinate C
    let edges v := (p v).edgesInChart C (hs v)
    let chart := R ∘ ix
    let out := torusFirstTreesPlanarChartOutput site
    let word v := (edges v).flatMap fun a => [(a.1,true),(a.2,false)]
    let g := firstIntegrationFastKernel D.cutoff
    let E := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) 0
    let Q := gaussianCovarianceJointCumulant (Matrix.of fun i j => g (chart i-chart j))
      (fun v => torusFirstTreesLocalConnectedInput chart out
        (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1) (word v)
          (((-1 : ℂ)^(edges v).length)*coef v) E)
    ExteriorAlgebra.map (gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d))) Q =
      firstSourceCombinedCumulant L M D.cutoff D.profile.toFun D.cutoff.d.1 c site
        (fun v => (p v).combined (fat v)) coef := by
  intro R ix edges chart out word g E Q
  let q v := (p v).combined (fat v)
  let m v := (firstSourceCombinedData L M (q v)).1
  let J v := (firstSourceCombinedData L M (q v)).2.2
  let idx := firstTreePatchEnum m
  let s := Fintype.card {x // x ∈ C}
  let iz := Fintype.equivFin {x // x ∈ C}
  have hpos (v : Fin (r+1)) (x : Fin (m v) × Bool) :
      firstTreePatchVertexEquiv.symm (firstTreeOriginalSlotPosition (J v) x) ∈ (p v).support := by
    have hw := firstTreeOriginalSlotPosition_mem (J v) x
    change firstTreeOriginalSlotPosition _ x ∈ firstTreePatchSupport
      (firstSourceCombinedData L M ((p v).combined (fat v))).2.2 at hw
    rw [combined_support] at hw
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hw
    have h := congrArg firstTreePatchVertexEquiv.symm he
    rw [Equiv.symm_apply_apply] at h
    exact h ▸ hu
  have hb (v : Fin (r+1)) (i : Fin (m v)) : (J v).black i ∈ C := by
    have h := hpos v (i,false)
    have he : firstTreePatchVertexEquiv.symm (firstTreeOriginalSlotPosition (J v) (i,false)) =
        blackVertex ((J v).black i) := by
      simp [firstTreeOriginalSlotPosition,firstTreePatchVertexEquiv,blackVertex,selectedPatchFourierCoord]
    rw [he] at h
    exact hs v (Finset.mem_image_of_mem _ h)
  have hw (v : Fin (r+1)) (i : Fin (m v)) : (J v).white i ∈ C := by
    have h := hpos v (i,true)
    have he : firstTreePatchVertexEquiv.symm (firstTreeOriginalSlotPosition (J v) (i,true)) =
        whiteVertex ((J v).white i) := by
      simp [firstTreeOriginalSlotPosition,firstTreePatchVertexEquiv,whiteVertex,selectedPatchFourierCoord]
    rw [he] at h
    exact hs v (Finset.mem_image_of_mem _ h)
  let B i := iz ⟨(J (idx i).1).black (idx i).2, hb (idx i).1 (idx i).2⟩
  let W i := iz ⟨(J (idx i).1).white (idx i).2, hw (idx i).1 (idx i).2⟩
  have hB i : ix (B i) = (J (idx i).1).black (idx i).2 :=
    congrArg Subtype.val (iz.symm_apply_apply _)
  have hW i : ix (W i) = (J (idx i).1).white (idx i).2 :=
    congrArg Subtype.val (iz.symm_apply_apply _)
  let word' v := (firstSourceCombinedWord L M (q v)).map fun x =>
      if x.2 then (W (idx.symm ⟨v,x.1⟩),false) else (B (idx.symm ⟨v,x.1⟩),true)
  let h := torusFirstTrees_planarChartCumulant_eq L M D hprofile c site chart q coef B W
    (fun i => congrArg R (hB i)) (fun i => congrArg R (hW i))
  dsimp only at h
  refine Eq.trans ?_ h
  apply congrArg (ExteriorAlgebra.map (gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d))))
  apply congrArg (gaussianCovarianceJointCumulant (Matrix.of fun i j => g (chart i-chart j)))
  funext v
  let fld := torusFirstTreesLocalConnectedField chart out
    (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1) E
  let val (x : HexVertex) := ∑ j : Fin s, if ix j = x.1 then fld (j,x.2) else 0
  have hi : Function.Injective ix := fun i j hh => iz.symm.injective (Subtype.ext hh)
  have hval (j : Fin s) (b : Bool) : val (ix j,b) = fld (j,b) := by
    unfold val
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hi.ne hk]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim

  have hword (x : Fin (m v) × Bool) :
      fld (if x.2 then (W (idx.symm ⟨v,x.1⟩),false) else (B (idx.symm ⟨v,x.1⟩),true)) =
      val (firstTreePatchVertexEquiv.symm (firstTreeOriginalSlotPosition (J v) x)) := by
    rcases x with ⟨i,b⟩
    let a := idx.symm ⟨v,i⟩
    have ha : idx a = ⟨v,i⟩ := idx.apply_symm_apply _
    have hbe := hB a
    have hwe := hW a
    rw [ha] at hbe hwe
    cases b
    · change fld (B a,true) = _
      rw [← hval (B a) true]
      simp [firstTreeOriginalSlotPosition,firstTreePatchVertexEquiv,selectedPatchFourierCoord,hbe]
    · change fld (W a,false) = _
      rw [← hval (W a) false]
      simp [firstTreeOriginalSlotPosition,firstTreePatchVertexEquiv,selectedPatchFourierCoord,hwe]
  have hpair := torusFirstTrees_planarCombinedProduct_eq_pairs L M (p v) (fat v) val
  dsimp only at hpair
  have hY : ((word' v).map (fun x => ExteriorAlgebra.ι ℂ (fld x))).prod =
      ((p v).edges.toList.map (fun a => ExteriorAlgebra.ι ℂ (val a.2) * ExteriorAlgebra.ι ℂ (val a.1))).prod := by
    unfold word'
    rw [List.map_map]
    exact (congrArg List.prod (List.map_congr_left (fun x _ =>
      congrArg (ExteriorAlgebra.ι ℂ) (hword x)))).trans hpair
  have hEdge := (p v).edgesInChart_recover C (hs v)
  have hg₂ := congrArg (fun l : List (HexVertex × HexVertex) => (l.map (fun a =>
    ExteriorAlgebra.ι ℂ (val a.2) * ExteriorAlgebra.ι ℂ (val a.1))).prod) hEdge
  simp only [List.map_map,Function.comp_def,blackVertex,whiteVertex] at hg₂
  change ((edges v).map (fun a => ExteriorAlgebra.ι ℂ (val (ix a.2,false)) *
    ExteriorAlgebra.ι ℂ (val (ix a.1,true)))).prod = _ at hg₂
  simp only [hval] at hg₂
  have hrev := torusFirstTrees_pairedProduct_reverse
    (fun a : Fin s × Fin s => fld (a.1,true))
    (fun a : Fin s × Fin s => fld (a.2,false)) (edges v)
  have hfw :
    ((word v).map (fun x => ExteriorAlgebra.ι ℂ (fld x))).prod =
      ((edges v).map (fun a =>
        ExteriorAlgebra.ι ℂ (fld (a.1,true)) * ExteriorAlgebra.ι ℂ (fld (a.2,false)))).prod := by
    unfold word
    generalize edges v = l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons,ih,mul_assoc]
  unfold torusFirstTreesLocalConnectedInput
  change (((-1 : ℂ)^(edges v).length)*coef v) •
      ((word v).map (fun x => ExteriorAlgebra.ι ℂ (fld x))).prod =
    coef v • ((word' v).map (fun x => ExteriorAlgebra.ι ℂ (fld x))).prod
  rw [hfw,hY,← hg₂,hrev,smul_smul,mul_comm (coef v)]

end TiltedIsing.Impl.RG
