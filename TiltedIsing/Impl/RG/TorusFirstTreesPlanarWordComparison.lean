-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCombinedInputs
public import TiltedIsing.Impl.RG.FirstParametersProfile
import TiltedIsing.Impl.RG.InfraredCutoffReality
import TiltedIsing.Impl.RG.TorusFirstTreesProjectedSiteCumulant
import Mathlib.Tactic

/-! # Actual planar source words on the complete original dimers -/

public section

open Classical
namespace TiltedIsing.Impl.RG

open Lozenge Dimers MeasureTheory
/-- The canonical planar pattern's two endpoints have the
literal original order. In particular the patch source word can be
read from the original black-first dimer pairs with their two slots
exchanged. -/
private theorem firstNodeOrientEdge_recovers {e : HexVertex × HexVertex}
    (ha : honeycomb.Adj e.1 e.2) (hb : e.1.2 = true) :
    (blackVertex (firstNodeOrientEdge e).1,whiteVertex (firstNodeOrientEdge e).2) = e := by
  rcases firstNodeOrientEdge_endpoints ha with h | h
  · exact h.symm
  · have := congrArg (fun z : HexVertex × HexVertex => z.1.2) h
    simp [hb,whiteVertex] at this

private theorem firstNode_orient_injOn (P : RGPlanarPattern) :
    Set.InjOn firstNodeOrientEdge (rgPlanarPatternEdges P : Set (HexVertex × HexVertex)) := by
  intro e he f hf hef
  have h₁ := P.2.1.mem_toFinset.mp he
  have h₂ := P.2.1.mem_toFinset.mp hf
  have hh := congrArg (fun p : HexCoord × HexCoord => (blackVertex p.1,whiteVertex p.2)) hef
  rw [firstNodeOrientEdge_recovers (P.1.2.1 _ h₁) (P.blackFirst _ h₁),
    firstNodeOrientEdge_recovers (P.1.2.1 _ h₂) (P.blackFirst _ h₂)] at hh
  exact hh

private theorem firstNode_orient_toList_perm (P : RGPlanarPattern) :
    ((rgPlanarPatternEdges P).toList.map firstNodeOrientEdge).Perm
      (firstNodePattern P).edges.toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
    ((List.nodup_map_iff_inj_on (Finset.nodup_toList _)).2 (by
      intro e he f hf
      exact firstNode_orient_injOn P (Finset.mem_toList.mp he) (Finset.mem_toList.mp hf)))
    (Finset.nodup_toList _)
  rw [Finset.toList_toFinset]
  change _ = (rgPlanarPatternEdges P).image firstNodeOrientEdge
  ext e
  simp [Finset.mem_image]

/-- The actual planar source word preserves the complete edge groups.
Its row/column order is white then black, after the signed exchange
from the original black–white Berezin order. -/
theorem torusFirstTrees_planarSourceWord_perm_pairs (P : RGPlanarPattern) :
    (firstTreePlanarSourceWord P).Perm
      ((rgPlanarPatternEdges P).toList.flatMap fun e => [e.2,e.1]) := by
  unfold firstTreePlanarSourceWord
  refine (((firstNode_orient_toList_perm P).symm.flatMap_right
    (fun e : HexCoord × HexCoord => [whiteVertex e.2,blackVertex e.1]))).trans ?_
  rw [List.flatMap_map]
  apply List.Perm.flatMap_left
  intro e he
  have he' := P.2.1.mem_toFinset.mp (Finset.mem_toList.mp he)
  have hh := firstNodeOrientEdge_recovers (P.1.2.1 _ he') (P.blackFirst _ he')
  rw [← congrArg Prod.snd hh,← congrArg Prod.fst hh]

/-- Read the physical position of every occurrence in the actual
planar combined word. The matching used to select fat patches has
no effect on this list. -/
theorem torusFirstTrees_combinedWord_map_positions (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) :
    ((firstSourceCombinedWord L M p).map fun x =>
      firstTreePatchVertexEquiv.symm
        (firstTreeOriginalSlotPosition (firstSourceCombinedData L M p).2.2 x)) =
      p.elim (fun q => firstTreePlanarSourceWord q.1) (fun e =>
        [whiteVertex (honeycombNeighborCoord e.1 e.2),blackVertex e.1]) := by
  cases p with
  | inl q =>
    simp only [firstSourceCombinedWord,firstTreeCanonicalSourceWord,firstSourceCombinedData,
      Sum.elim_inl,List.map_ofFn]
    trans List.ofFn (firstTreePlanarSourceWord q.1).get
    · congr 1
      funext i
      have hh := congrArg Subtype.val
        ((firstTreeOriginalSlotEquiv (firstTreeCanonicalInputData L M q).2.2).apply_symm_apply
          ⟨firstTreePatchVertexEquiv ((firstTreePlanarSourceWord q.1).get i),by
            rw [firstTreeCanonicalInputData_support]
            exact Finset.mem_image.mpr ⟨_,firstTreePlanarWord_mem_support _ _
              (firstTreePlanarSourceWord_mem_support _ _ (List.get_mem _ _)),rfl⟩⟩)
      change firstTreeOriginalSlotPosition _ _ = _ at hh
      rw [Function.comp_apply,hh,Equiv.symm_apply_apply]
    · exact List.ofFn_get _
  | inr e =>
    simp [firstSourceCombinedWord,firstSourceCombinedData,firstSourceFreePatch,
      firstTreeOriginalSlotPosition,firstTreePatchVertexEquiv,selectedPatchFourierCoord,
      blackVertex,whiteVertex]

private theorem canonicalExternalSymbol_even (w : LiquidHoneycombWeights)
    (d : ℝ) (k : ℝ × ℝ) :
    firstIntegrationExternalCutoffSymbol w firstParametersProfile.toFun d (-k) =
    firstIntegrationExternalCutoffSymbol w firstParametersProfile.toFun d k := by
  have h := firstIntegrationExternalCutoffSymbol_conj w
    (ζ := firstParametersProfile.toFun) (fun q => by
      simp [firstParametersProfile, infraredExternalCutoffProfile_even]) d k
  rw [h]
  simp [firstIntegrationExternalCutoffSymbol, firstIntegrationRescaledSymbol, firstParametersProfile]

/-- The canonical ordinary external kernel is even. This identifies
the two local representations of the dual external leg, which use
opposite Fourier displacements before the planar limit. -/
theorem torusFirstTrees_canonicalExternalKernel_even (w : LiquidHoneycombWeights)
    (d : ℝ) (x : ℤ × ℤ) :
    firstIntegrationExternalKernel w firstParametersProfile.toFun d 0 (-x) =
      firstIntegrationExternalKernel w firstParametersProfile.toFun d 0 x := by
  let f (k : ℝ × ℝ) := firstIntegrationExternalCutoffSymbol w firstParametersProfile.toFun d k
  let z : ℝ × ℝ := (x.1,x.2)
  suffices shellInverseFourierInterpolation f (-z) = shellInverseFourierInterpolation f z by
    simpa [firstIntegrationExternalKernel, f, z] using this
  unfold shellInverseFourierInterpolation
  congr 1
  let F (k : ℝ × ℝ) := f k * Complex.exp (Complex.I * (momentumPairing k z : ℂ))
  have h (k : ℝ × ℝ) : f k * Complex.exp (Complex.I * (momentumPairing k (-z) : ℂ)) = F (-k) := by
    dsimp only [F, f]
    rw [canonicalExternalSymbol_even]
    congr 2
    simp [momentumPairing]
  simp_rw [h]
  exact integral_neg_eq_self F _

/-- Equality of the paired planar product after grouping its raw
original dimers. The paired permutation moves whole even factors. -/
theorem torusFirstTrees_planarSourceProduct_eq_pairs {M : Type*} [AddCommGroup M] [Module ℂ M]
    (P : RGPlanarPattern) (V : HexVertex → M) :
    (List.map (fun x => ExteriorAlgebra.ι ℂ (V x)) (firstTreePlanarSourceWord P)).prod =
      ((rgPlanarPatternEdges P).toList.map (fun e =>
        ExteriorAlgebra.ι ℂ (V e.2) * ExteriorAlgebra.ι ℂ (V e.1))).prod := by
  let f (x : HexVertex) := ExteriorAlgebra.ι ℂ (V x)
  let b (e : HexCoord × HexCoord) := V (whiteVertex e.2)
  let w (e : HexCoord × HexCoord) := V (blackVertex e.1)
  let Q (e : HexCoord × HexCoord) := ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e)
  have hm (l : List (HexCoord × HexCoord)) :
      (List.map f (l.flatMap (fun e => [whiteVertex e.2,blackVertex e.1]))).prod =
        (l.map Q).prod := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp [Q,f,b,w,List.flatMap_cons,ih,mul_assoc]
  unfold firstTreePlanarSourceWord
  change (List.map f _).prod = _
  rw [hm]
  calc
    _ = (((rgPlanarPatternEdges P).toList.map firstNodeOrientEdge).map Q).prod :=
      torusFirstTrees_paired_list_perm b w (firstNode_orient_toList_perm P).symm
    _ = _ := by
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro e he
      have he' := P.2.1.mem_toFinset.mp (Finset.mem_toList.mp he)
      have hh := firstNodeOrientEdge_recovers (P.1.2.1 _ he') (P.blackFirst _ he')
      change Q (firstNodeOrientEdge e) = _
      unfold Q b w
      rw [← congrArg Prod.snd hh,← congrArg Prod.fst hh]

end TiltedIsing.Impl.RG
