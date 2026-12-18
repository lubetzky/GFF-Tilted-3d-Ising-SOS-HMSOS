-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesInputWords
public import TiltedIsing.Impl.RG.FirstNodePattern
import Mathlib.Tactic

/-! # Actual planar matching monomials and their complete occurrences

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Every edge contributes its black
then white generator. Partial matching disjointness makes the resulting
word injective inside each input; no condition is imposed between inputs.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- Original black/white pair word of an actual planar input pattern. -/
noncomputable def firstTreePlanarWord (P : RGPlanarPattern) : List HexVertex :=
  (firstNodePattern P).edges.toList.flatMap
    (fun e => [Lozenge.blackVertex e.1,Lozenge.whiteVertex e.2])

private theorem pairWord_length {E X : Type*} (l : List E) (b w : E → X) :
    (l.flatMap (fun e => [b e,w e])).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.flatMap_cons,List.length_append,
      List.length_cons,List.length_nil,List.length_cons,ih]; omega

/-- Paired word in the dual Gaussian slot convention used by the canonical
selected matrix (Remark 4.5 [`rem:rg-sources`]). Its physical white occurrence precedes
its physical black occurrence because the canonical slot map sends them
to the Gaussian black and white generators, respectively. -/
noncomputable def firstTreePlanarSourceWord (P : RGPlanarPattern) : List HexVertex :=
  (firstNodePattern P).edges.toList.flatMap
    (fun e => [Lozenge.whiteVertex e.2,Lozenge.blackVertex e.1])

theorem firstTreePlanarSourceWord_length (P : RGPlanarPattern) :
    (firstTreePlanarSourceWord P).length = 2*rgPlanarPatternSize P := by
  rw [firstTreePlanarSourceWord,pairWord_length,Finset.length_toList,firstNodePattern_card]

/-- Each complete input contains exactly its two occurrences per dimer. -/
theorem firstTreePlanarWord_length (P : RGPlanarPattern) :
    (firstTreePlanarWord P).length = 2*rgPlanarPatternSize P := by
  rw [firstTreePlanarWord,pairWord_length,Finset.length_toList,firstNodePattern_card]

/-- Complete-even hypothesis of the cumulant formula for actual inputs. -/
theorem firstTreePlanarWord_even (P : RGPlanarPattern) :
    Even (firstTreePlanarWord P).length := by
  rw [firstTreePlanarWord_length]
  exact even_two_mul _

/-- Disjoint edges of a partial matching have disjoint occurrence pairs. -/
theorem firstTreePlanarPair_disjoint (P : RGPlanarPattern)
    (e f : HexCoord × HexCoord) (he : e ∈ (firstNodePattern P).edges)
    (hf : f ∈ (firstNodePattern P).edges) (hne : e ≠ f) :
    List.Disjoint [Lozenge.blackVertex e.1,Lozenge.whiteVertex e.2]
      [Lozenge.blackVertex f.1,Lozenge.whiteVertex f.2] := by
  intro x hx hy
  simp only [List.mem_cons,List.not_mem_nil,false_or,or_false] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hne ((firstNodePattern P).black_unique e he f hf
      (congrArg (fun z : HexVertex => z.1) (hx.symm.trans hy)))
  · have h := congrArg (fun z : HexVertex => z.2) (hx.symm.trans hy)
    simp [Lozenge.blackVertex,Lozenge.whiteVertex] at h
  · have h := congrArg (fun z : HexVertex => z.2) (hx.symm.trans hy)
    simp [Lozenge.blackVertex,Lozenge.whiteVertex] at h
  · exact hne ((firstNodePattern P).white_unique e he f hf
      (congrArg (fun z : HexVertex => z.1) (hx.symm.trans hy)))

/-- The actual matching word contains each physical vertex once. This
implies all retained-choice endpoint injections used in the tree bound. -/
theorem firstTreePlanarWord_nodup (P : RGPlanarPattern) :
    (firstTreePlanarWord P).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro e he
    simp [Lozenge.blackVertex,Lozenge.whiteVertex]
  · apply (Finset.nodup_toList (firstNodePattern P).edges).imp_of_mem
    intro e f he hf hne
    exact firstTreePlanarPair_disjoint P e f (Finset.mem_toList.mp he)
      (Finset.mem_toList.mp hf) hne

theorem firstTreePlanarSourceWord_nodup (P : RGPlanarPattern) :
    (firstTreePlanarSourceWord P).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro e he
    simp [Lozenge.blackVertex,Lozenge.whiteVertex]
  · apply (Finset.nodup_toList (firstNodePattern P).edges).imp_of_mem
    intro e f he hf hne x hx hy
    have hx' : x ∈ [Lozenge.blackVertex e.1,Lozenge.whiteVertex e.2] := by
      simpa [or_comm] using hx
    have hy' : x ∈ [Lozenge.blackVertex f.1,Lozenge.whiteVertex f.2] := by
      simpa [or_comm] using hy
    exact firstTreePlanarPair_disjoint P e f (Finset.mem_toList.mp he)
      (Finset.mem_toList.mp hf) hne hx' hy'

theorem firstTreePlanarSourceWord_mem_support (P : RGPlanarPattern) (x : HexVertex)
    (hx : x ∈ firstTreePlanarSourceWord P) : x ∈ firstTreePlanarWord P := by
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hx
  apply List.mem_flatMap.mpr
  refine ⟨e,he,?_⟩
  simpa [or_comm] using hx

/-- Exact algebraic linkage: the occurrence insertion is the product
of the actual black/white pairs in the input matching word. -/
theorem firstTreePlanarWordFamily_insertion
    {V : Type*} [Fintype V] [LinearOrder V] (P : V → RGPlanarPattern)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (v : HexVertex → Y) (i : V) :
    (firstTreeInputWordFamily (fun i => firstTreePlanarWord (P i))).insertion
      (v ∘ firstTreeInputSlotLabel (fun i => firstTreePlanarWord (P i))) i =
      (((firstNodePattern (P i)).edges.toList).map (fun e =>
        ExteriorAlgebra.ι ℂ (v (Lozenge.blackVertex e.1)) *
          ExteriorAlgebra.ι ℂ (v (Lozenge.whiteVertex e.2)))).prod := by
  rw [firstTreeInputWordFamily_insertion]
  simp only [firstTreePlanarWord,List.map_flatMap,List.flatMap, List.prod_flatten,List.map_map]
  simp [Function.comp_def]

/-- Actual planar inputs satisfy the complete-even premise. -/
theorem firstTreePlanarWordFamily_even
    {V : Type*} [Fintype V] [LinearOrder V] (P : V → RGPlanarPattern) :
    ∀ i, Even ((firstTreeInputWordFamily (fun i => firstTreePlanarWord (P i))).words i).length :=
  firstTreeInputWordFamily_even _ (fun i => firstTreePlanarWord_even (P i))

/-- The physical vertex of every actual matching-word occurrence is
in the actual input support used by the global tree summation. -/
theorem firstTreePlanarWord_mem_support (P : RGPlanarPattern) (x : HexVertex)
    (hx : x ∈ firstTreePlanarWord P) : x ∈ rgPlanarPatternSupportFinset P := by
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hx
  have he' : e ∈ (firstNodePattern P).edges := Finset.mem_toList.mp he
  obtain ⟨f,hf,hef⟩ := Finset.mem_image.mp he'
  subst e
  have hf' : f ∈ P.1.1 := P.2.1.mem_toFinset.mp hf
  have hadj := P.1.2.1 f hf'
  simp only [List.mem_cons,List.not_mem_nil,false_or,or_false] at hx
  apply Finset.mem_biUnion.mpr
  refine ⟨f,hf,?_⟩
  rcases hx with hx | hx
  · rw [hx]
    rcases firstNodeOrientEdge_black_mem hadj with h | h <;> simp [h]
  · rw [hx]
    rcases firstNodeOrientEdge_white_mem hadj with h | h <;> simp [h]

/-- The actual complete planar inputs discharge the endpoint-injectivity
condition of every retained fast-role support bound. -/
theorem firstTreePlanarWordFamily_position_injective
    {V : Type*} [Fintype V] [LinearOrder V] (P : V → RGPlanarPattern) :
    Function.Injective (fun j =>
      ((firstTreeInputWordFamily (fun i => firstTreePlanarWord (P i))).owner j,
        firstTreeInputSlotLabel (fun i => firstTreePlanarWord (P i)) j)) :=
  firstTreeInputWordFamily_position_injective _ (fun i => firstTreePlanarWord_nodup (P i))

end TiltedIsing.Impl.RG
