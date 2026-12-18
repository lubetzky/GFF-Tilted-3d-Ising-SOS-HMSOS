-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepGraphMonomials
import Mathlib.Tactic

/-! # Free sources in the exact physical graph adapter

Remark 4.5 [`rem:rg-sources`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The source carrier is independent of Ω.
Auxiliary edges have zero source, so their free-source terms vanish.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The free source on the complete auxiliary graph is exactly the sum
of the original physical source edges. -/
theorem firstBulkAugmented_freeSource {n : ℕ} (G : FiniteBipartiteGraph n)
    (K : Fin (n+n) × Fin (n+n) → ℂ) (a : WindowEdge G → ℂ) :
    bipartiteFreeSource (completeWindowGraph (n+n)) K (augmentedWindowSource G a) =
      ∑ d : WindowEdge G, (K (augmentedWindowEdge d.val) * (Complex.exp (a d)-1)) •
        pair (windowIndex n d.val.1) (windowIndex n d.val.2) := by
  let encode := fun d : WindowEdge G => augmentedWindowEdge d.val
  have hinj : Function.Injective encode := by
    intro d e h
    exact Subtype.ext (augmentedWindowEdge_injective h)
  have hz (e : Fin (n+n) × Fin (n+n)) (he : e ∉ Set.range encode) :
      augmentedWindowSource G a e = 0 := by
    unfold augmentedWindowSource
    apply Finset.sum_eq_zero
    intro d hd
    exact if_neg (fun (h : augmentedWindowEdge d.val = e) => he ⟨d,h⟩)
  have hs := Fintype.sum_of_injective encode hinj
    (fun d : WindowEdge G => (K (augmentedWindowEdge d.val) * (Complex.exp (a d)-1)) •
      pair (windowIndex n d.val.1) (windowIndex n d.val.2))
    (fun e : Fin (n+n) × Fin (n+n) =>
      (K e * (Complex.exp (augmentedWindowSource G a e)-1)) • pair e.1 e.2)
    (fun e he => by rw [hz e he]; simp)
    (fun d => by rw [firstBulkAugmentedSource_edge]; rfl)
  simpa [bipartiteFreeSource,bilinearForm,bipartiteSourceKernel,completeWindowGraph,
    bipartiteSourceWeight,Matrix.sub_apply,Finset.univ_product_univ,
    Fintype.sum_prod_type,mul_sub] using hs.symm

/-- Positive dual paired order for the whole actual free source. -/
theorem firstBulkAugmented_dual_freeSource {n : ℕ} (G : FiniteBipartiteGraph n)
    (K : Fin (n+n) × Fin (n+n) → ℂ) (a : WindowEdge G → ℂ) :
    ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
      (bipartiteFreeSource (completeWindowGraph (n+n)) K (augmentedWindowSource G a)) =
      ∑ d : WindowEdge G, (K (augmentedWindowEdge d.val) * (Complex.exp (a d)-1)) •
        pair (windowIndex n d.val.2) (windowIndex n d.val.1) := by
  rw [firstBulkAugmented_freeSource]
  simp only [map_sum,map_smul,firstBulkDualGeneratorMap_pair]

end TiltedIsing.Impl.RG
