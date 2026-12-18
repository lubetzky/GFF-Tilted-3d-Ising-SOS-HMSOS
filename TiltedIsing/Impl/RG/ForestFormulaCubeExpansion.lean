-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaParameters
public import TiltedIsing.Impl.RG.ForestFormulaSectors
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# From ordered forest sectors to cube integrals

Assembly of the polynomial Brydges–Kennedy formula used at source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`].
The cube of an unordered forest is indexed by its actual edge labels.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V E : Type*} [Fintype E] [LinearOrder E]

/-- Enumerate the edge subtype in the prescribed history order. -/
@[expose] noncomputable def forestOrderEquiv (S : Finset E) (es : List E)
    (hes : es ∈ forestEdgeOrders S) : Fin es.length ≃ S :=
  (List.Nodup.getEquiv es (((mem_forestEdgeOrders S es).mp hes).nodup_iff.mpr
    S.nodup_toList)).trans (Equiv.subtypeEquivRight fun e =>
      ((mem_forestEdgeOrders S es).mp hes).mem_iff.trans (Finset.mem_toList))

@[simp] theorem forestOrderEquiv_val (S : Finset E) (es : List E)
    (hes : es ∈ forestEdgeOrders S) (i : Fin es.length) :
    (forestOrderEquiv S es hes i).val = es.get i := rfl

theorem forestOrderEquiv_ofFn_map (S : Finset E) (es : List E)
    (hes : es ∈ forestEdgeOrders S) :
    (List.ofFn (forestOrderEquiv S es hes)).map Subtype.val = es := by
  rw [List.map_ofFn]
  simpa only [Function.comp_def, forestOrderEquiv_val] using List.ofFn_get es

private theorem subtype_univ_list_map_perm (S : Finset E) :
    ((Finset.univ : Finset S).toList.map Subtype.val).Perm S.toList := by
  apply (List.perm_ext_iff_of_nodup
    ((Finset.nodup_toList _).map Subtype.val_injective) S.nodup_toList).mpr
  intro e
  simp

/-- The orderings of an edge set are the coordinate orderings of its parameter
cube, after forgetting subtype proofs. -/
theorem forestEdgeOrders_eq_image_cubeOrders (S : Finset E) :
    forestEdgeOrders S = (forestCubeOrders : Finset (List S)).image
      (List.map Subtype.val) := by
  ext es
  constructor
  · intro hes
    let e := forestOrderEquiv S es hes
    refine Finset.mem_image.mpr ⟨List.ofFn e, ?_, forestOrderEquiv_ofFn_map S es hes⟩
    rw [mem_forestCubeOrders_iff]
    apply (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr
    · intro a
      simp only [List.mem_ofFn, Finset.mem_toList, Finset.mem_univ, iff_true]
      exact e.surjective a
    · exact List.nodup_ofFn.mpr e.injective
  · rintro h
    obtain ⟨ls, hls, rfl⟩ := Finset.mem_image.mp h
    rw [mem_forestEdgeOrders]
    exact (((mem_forestCubeOrders_iff ls).mp hls).map Subtype.val).trans
      (subtype_univ_list_map_perm S)

/-- On the simplex of an ordered history, its terminal coordinates are exactly
the forest interpolation of the corresponding unordered edge parameters. -/
theorem forestHistoryParameterPoint_on_simplex (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    (S : Finset E) (es : List E) (hes : es ∈ forestEdgeOrders S)
    (h : Fin es.length → ℝ) (hh : h ∈ forestOrderedSimplex es.length 1) :
    forestHistoryParameterPoint a b es ⊥ (fun _ => 0) h =
      fun e => forestInterpolation (forestEdgeSetGraph a b S)
        (forestEdgeParameters a b S (fun f => h ((forestOrderEquiv S es hes).symm f)))
          (a e) (b e) := by
  let e := forestOrderEquiv S es hes
  let w := forestEdgeParameters a b S (fun f => h (e.symm f))
  have hw (i : Fin es.length) : w s(a (es.get i), b (es.get i)) = h i := by
    change forestEdgeParameters a b S (fun f => h (e.symm f)) s(a (e i), b (e i)) = h i
    rw [forestEdgeParameters_apply a b hinj]
    simp
  have hsamp : (fun i => w s(a (es.get i), b (es.get i))) = h := funext hw
  have hcube := (mem_forestOrderedSimplex_iff _ _ h).mp hh
  have hc : ∀ f ∈ es, w s(a f, b f) ∈ Set.Icc (0 : ℝ) 1 := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.get_of_mem hf
    rw [hw]
    exact ⟨hcube.1 i, hcube.2.1 i⟩
  have hp : es.Pairwise (fun f g => w s(a g, b g) ≤ w s(a f, b f)) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    rw [hw, hw]
    exact hcube.2.2 hij.le
  conv_lhs => rw [← hsamp]
  rw [forestHistoryParameterPoint_eq_interpolation a b hab w es hc hp]
  have hgraph : forestHistoryGraph a b ⊥ es = forestEdgeSetGraph a b S :=
    forestHistoryGraph_perm a b ⊥ ((mem_forestEdgeOrders S es).mp hes)
  rw [hgraph]

/-- One history contribution is the sector integral of the actual forest
derivative at the actual minimum-path interpolation. -/
theorem forestHistoryIntegral_eq_cubeSector (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    (S : Finset E) (hS : S ∈ forestEdgeSets a b)
    (es : List E) (hes : es ∈ forestEdgeOrders S) (p : MvPolynomial E ℝ) :
    forestHistoryIntegral a b es ⊥ (fun _ => 0) 1 p =
      ∫ h in forestWeakCubeSector 1 (List.ofFn (forestOrderEquiv S es hes)),
        eval (fun e => forestInterpolation (forestEdgeSetGraph a b S)
          (forestEdgeParameters a b S h) (a e) (b e)) (forestDerivative S p) := by
  let e := forestOrderEquiv S es hes
  let f := fun h : S → ℝ => eval (fun e => forestInterpolation (forestEdgeSetGraph a b S)
    (forestEdgeParameters a b S h) (a e) (b e)) (forestDerivative S p)
  have hf : Continuous f := continuous_forestDerivative_interpolation a b S
    ((mem_forestEdgeSets a b S).mp hS) p
  calc
    _ = ∫ h in forestOrderedSimplex es.length 1,
        eval (forestHistoryParameterPoint a b es ⊥ (fun _ => 0) h)
          (forestHistoryDerivative es p) :=
      forestHistoryIntegral_eq_simplex a b es ⊥ (fun _ => 0) (by norm_num) p
    _ = ∫ h in forestOrderedSimplex es.length 1, f (fun a => h (e.symm a)) := by
      apply setIntegral_congr_fun (isClosed_forestOrderedSimplex _ _).measurableSet
      intro h hh
      dsimp only
      rw [forestHistoryParameterPoint_on_simplex a b hab hinj S es hes h hh,
        forestHistoryDerivative_eq_finset
          (((mem_forestEdgeOrders S es).mp hes).nodup_iff.mpr S.nodup_toList) p,
        forestEdgeOrders_toFinset hes]
    _ = forestNestedIntegral es.length 1 (fun h => f (fun a => h (e.symm a))) :=
      integral_forestOrderedSimplex_eq_nested es.length (by norm_num) _
        (hf.comp (continuous_pi fun a => continuous_apply (e.symm a)))
    _ = _ := (integral_forestWeakCubeSector_eq_nested e (by norm_num) f hf).symm

/-- The polynomial Brydges–Kennedy Taylor forest formula. Pair-variable labels
are distinct loopless unordered pairs; the polynomial is arbitrary. Each forest
contributes its derivative integrated over its actual parameter cube, at the
minimum-path interpolation (zero between components and one on the diagonal).
This is the polynomial case needed by the Gaussian moment in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. -/
theorem polynomial_unordered_forest_formula (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (hinj : Function.Injective (fun e => s(a e, b e)))
    (p : MvPolynomial E ℝ) :
    eval (fun _ => (1 : ℝ)) p =
      ∑ S ∈ forestEdgeSets a b,
        ∫ h in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          eval (fun e => forestInterpolation (forestEdgeSetGraph a b S)
            (forestEdgeParameters a b S h) (a e) (b e)) (forestDerivative S p) := by
  classical
  letI forestDecEq : DecidableEq E := Classical.decEq _
  rw [polynomial_ordered_history_formula a b hab,
    forestHistories_eq_biUnion_edgeOrders a b hab hinj]
  conv_lhs => rw [Finset.sum_biUnion (forestEdgeOrders_pairwiseDisjoint a b)]
  clear forestDecEq
  apply Finset.sum_congr rfl
  intro S hS
  let f := fun h : S → ℝ => eval (fun e => forestInterpolation (forestEdgeSetGraph a b S)
    (forestEdgeParameters a b S h) (a e) (b e)) (forestDerivative S p)
  have hf : Continuous f := continuous_forestDerivative_interpolation a b S
    ((mem_forestEdgeSets a b S).mp hS) p
  rw [integral_cube_eq_sum_weakForestSectors 1 f hf.integrableOn_Icc,
    forestEdgeOrders_eq_image_cubeOrders S,
    Finset.sum_image (fun _ _ _ _ heq =>
      (List.map_injective_iff.mpr Subtype.val_injective) heq)]
  apply Finset.sum_congr rfl
  intro ls hls
  have hes : ls.map Subtype.val ∈ forestEdgeOrders S := by
    rw [forestEdgeOrders_eq_image_cubeOrders]
    exact Finset.mem_image.mpr ⟨ls, hls, rfl⟩
  rw [forestHistoryIntegral_eq_cubeSector a b hab hinj S hS _ hes p]
  have horder : List.ofFn (forestOrderEquiv S (ls.map Subtype.val) hes) = ls := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    exact forestOrderEquiv_ofFn_map S _ hes
  rw [horder]

end TiltedIsing.Impl.RG
