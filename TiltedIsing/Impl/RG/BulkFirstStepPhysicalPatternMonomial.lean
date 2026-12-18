-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepPhysicalPatternEncoding
public import TiltedIsing.Impl.RG.BulkFirstStepMatchingWeightObstruction
import Mathlib.Tactic

/-! # Exact physical monomials under finite graph encoding

Remark 4.5 [`rem:rg-sources`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The original coefficient, each physical
edge weight, every exponential source factor and the complete dual pair
word are retained before exponentiation.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Products of commuting edge factors are independent of the enumeration
used by an injective finite encoding. -/
theorem firstBulkProduct_toList_image {α β M : Type*} [Monoid M]
    [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α → β)
    (hf : Function.Injective f) (g : β → M) (hg : ∀ x y, Commute (g x) (g y)) :
    ((s.image f).toList.map g).prod = (s.toList.map (g ∘ f)).prod := by
  have hn : (s.toList.map f).Nodup := s.nodup_toList.map hf
  have hp := List.toFinset_toList hn
  have he : (s.toList.map f).toFinset = s.image f := by
    ext x
    simp
  rw [he] at hp
  have hc : ((s.image f).toList.map g).Pairwise Commute := by
    exact List.pairwise_of_forall_mem_list (fun x hx y hy => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hy
      exact hg x y)
  simpa only [List.map_map] using (hp.map g).prod_eq' hc

/-- The actual source multiplier in physical edge coordinates. There is
one source per geometric edge, independent of its ordered presentation. -/
theorem firstBulkPatternSourceMultiplier_physical (P : RGPlanarPattern)
    (A : HexCoord × HexCoord → ℂ) :
    rgPlanarPatternSourceMultiplier P (A ∘ firstNodeOrientEdge) =
      ∏ e ∈ (firstNodePattern P).edges, Complex.exp (A e) := by
  unfold rgPlanarPatternSourceMultiplier
  change _ = ∏ e ∈ (rgPlanarPatternEdges P).image firstNodeOrientEdge, _
  rw [Finset.prod_image]
  · rfl
  · intro e he f hf h
    exact firstNodePattern_edge_eq_of_shared P e he f hf (Or.inl (congrArg Prod.fst h))

/-- A scalar physical edge product survives graph encoding exactly. -/
theorem firstBulkGraphPattern_product {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern)
    (hP : FirstBulkGraphContainsPattern G b u P) (f : HexCoord × HexCoord → ℂ) :
    (∏ e ∈ (firstBulkGraphPattern G b u P hP).val, f (firstBulkGraphEdge b u e)) =
      ∏ e ∈ (firstNodePattern P).edges, f e := by
  rw [← firstBulkGraphPattern_image G b u P hP,
    Finset.prod_image (firstBulkGraphEdge_injective b u).injOn]

/-- Complete physical dual pair word, with every original endpoint.
No equality of moments is substituted for equality of monomials. -/
theorem firstBulkGraphPattern_word {n d : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern)
    (hP : FirstBulkGraphContainsPattern G b u P) (field : HexVertex → GeneratorSpace d) :
    ((firstTreePlanarSourceWord P).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
      ((firstBulkGraphPattern G b u P hP).val.toList.map (fun e =>
        ExteriorAlgebra.ι ℂ (field (whiteVertex (u e.2))) *
          ExteriorAlgebra.ι ℂ (field (blackVertex (b e.1))))).prod := by
  have hp := firstBulkProduct_toList_image
    (firstBulkGraphPattern G b u P hP).val (firstBulkGraphEdge b u)
    (firstBulkGraphEdge_injective b u)
    (fun e => ExteriorAlgebra.ι ℂ (field (whiteVertex e.2)) *
      ExteriorAlgebra.ι ℂ (field (blackVertex e.1)))
    (fun x y => generator_pairs_commute d _ _ _ _)
  rw [firstBulkGraphPattern_image G b u P hP] at hp
  simpa [firstTreePlanarSourceWord,List.map_flatMap,List.flatMap,List.prod_flatten,List.map_map,
    Function.comp_def,firstBulkGraphEdge] using hp

/-- The exact original unsplit weighted pattern monomial in graph
coordinates, including the source multiplier and dual paired order. -/
theorem firstBulkGraphPattern_full_monomial {n d : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern)
    (hP : FirstBulkGraphContainsPattern G b u P) (w : LiquidHoneycombWeights)
    (A : HexCoord × HexCoord → ℂ) (z : ℂ) (field : HexVertex → GeneratorSpace d) :
    (rgPlanarPatternSourceMultiplier P (A ∘ firstNodeOrientEdge) * z *
      ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e) •
      ((firstTreePlanarSourceWord P).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
    (z * ∏ e ∈ (firstBulkGraphPattern G b u P hP).val,
      (planeEdgeWeight w (b e.1) (u e.2) : ℂ) * Complex.exp (A (b e.1,u e.2))) •
      ((firstBulkGraphPattern G b u P hP).val.toList.map (fun e =>
        ExteriorAlgebra.ι ℂ (field (whiteVertex (u e.2))) *
          ExteriorAlgebra.ι ℂ (field (blackVertex (b e.1))))).prod := by
  rw [firstBulkGraphPattern_word G b u P hP field,
    firstBulkPatternSourceMultiplier_physical,
    firstBulkCanonicalPatternEdgeProduct_physical]
  simp only [mul_one]
  congr 1
  rw [← firstBulkGraphPattern_product G b u P hP,
    ← firstBulkGraphPattern_product G b u P hP,Finset.prod_mul_distrib]
  simp only [firstBulkGraphEdge]
  ring

end TiltedIsing.Impl.RG
