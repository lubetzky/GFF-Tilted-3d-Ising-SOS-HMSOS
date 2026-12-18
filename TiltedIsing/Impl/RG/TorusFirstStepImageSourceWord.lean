-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPatch
public import TiltedIsing.Impl.RG.FirstTreesSourceCumulants
import Mathlib.Tactic

/-! # The torus word of a projected planar pattern and the planar source word

The actual torus input of a pattern is the product of its edge words
`[black, white]`, taken in the order of the finite set of edge orbits. The
planar canonical input is the product of the planar source word, whose edge
words are `[white, black]`, taken in the order of the oriented planar edges.
For an embedded planar pattern the two words have the same pairs: the torus
edge orbits are the projections of the planar edges, with the same two
endpoints. Products of pairs are even and commute, so only the order inside
each pair matters, and it contributes `-1` per dimer.

This replaces the unit phases chosen by `firstTreeExteriorWord_perm_phase` in
the comparison of torus and planar inputs: no phase is chosen, and the only
sign is the explicit `(-1) ^ size`, which is the patch input sign
`torusFirstTreesPatchInputSign` of the torus coefficient.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The site and colour label of a quotient vertex in the torus words:
colour index `0` on black and `1` on white. -/
@[expose] noncomputable def torusFirstStepImageTorusLabel (T : RGTorusShape)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2 :=
  ((rgBerezinCoordinateIndex T).symm v.1, if v.2 then 0 else 1)

/-- A projected planar edge with black first has the torus edge word of its
two projected endpoints, black first. -/
theorem torusFirstStep_planarEdgeOrbit_word (T : RGTorusShape) (e : HexVertex × HexVertex)
    (hadj : honeycomb.Adj e.1 e.2) (hb : e.1.2 = true) :
    torusFirstTreesPatternEdgeWord (rgPlanarEdgeOrbit T e) =
      [torusFirstStepImageTorusLabel T (quotientHex (rgPeriodLattice T.basis) e.1),
        torusFirstStepImageTorusLabel T (quotientHex (rgPeriodLattice T.basis) e.2)] := by
  let L := rgPeriodLattice T.basis
  rcases e with ⟨⟨x, b⟩, v⟩
  simp only at hb
  subst hb
  change honeycomb.Adj (blackVertex x) v at hadj
  obtain ⟨j, rfl⟩ := (honeycomb_adj_black_iff x v).mp hadj
  have hwe : rgTorusEdgeWhiteEndpoint (rgPlanarEdgeOrbit T (blackVertex x,
      whiteVertex (honeycombNeighborCoord x j))) =
      quotientHex L (whiteVertex (honeycombNeighborCoord x j)) := by
    change quotientNeighbor L (quotientHex L (blackVertex x))
      (edgeOrientation (blackVertex x) (whiteVertex (honeycombNeighborCoord x j))) = _
    rw [quotientNeighbor_mk, lozengeNeighbor_edgeOrientation hadj]
  have hwe' : rgBerezinWhiteEndpoint (rgPlanarEdgeOrbit T ((x, true),
      whiteVertex (honeycombNeighborCoord x j))) =
      quotientHex L (whiteVertex (honeycombNeighborCoord x j)) := hwe
  unfold torusFirstTreesPatternEdgeWord
  rw [hwe']
  simp [torusFirstStepImageTorusLabel, rgBerezinBlackEndpoint, rgPlanarEdgeOrbit, quotientHex,
    whiteVertex]
  rfl

/-- The product of a word built from pairs is the product of the pair products. -/
theorem torusFirstStep_flatMap_pair_prod {E X A : Type*} [Monoid A] (l : List E)
    (b w : E → X) (g : X → A) :
    ((l.flatMap fun e => [b e, w e]).map g).prod = (l.map fun e => g (b e) * g (w e)).prod := by
  induction l with
  | nil => simp
  | cons e l ih => simp [List.flatMap_cons, ih, mul_assoc]

/-- Products of two exterior generators commute with each other. -/
theorem torusFirstStep_exteriorPair_commute {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a b c d : M) :
    Commute (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b)
      (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) := by
  have h (x y : M) : ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y =
      -(ExteriorAlgebra.ι ℂ y * ExteriorAlgebra.ι ℂ x) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  have hone (x : M) : (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) * ExteriorAlgebra.ι ℂ x =
      ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) := by
    calc (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) * ExteriorAlgebra.ι ℂ x
        = ExteriorAlgebra.ι ℂ a * (ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ x) := mul_assoc _ _ _
      _ = -((ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ x) * ExteriorAlgebra.ι ℂ b) := by
          rw [h b x, mul_neg, mul_assoc]
      _ = ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) := by
          rw [h a x, neg_mul, neg_neg, mul_assoc]
  change (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) *
      (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) =
    (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) *
      (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b)
  rw [← mul_assoc, hone c, mul_assoc, hone d, ← mul_assoc]

/-- The list of an injective image of a finite set is a permutation of the
mapped list. -/
theorem torusFirstStep_toList_image_perm {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (hf : Set.InjOn f s) : (s.image f).toList.Perm (s.toList.map f) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
  · exact (Finset.nodup_toList s).map_on
      (fun x hx y hy h => hf (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy) h)
  · ext x
    simp

/-- A product of pair products over a finite set does not depend on the
listing order. -/
theorem torusFirstStep_pairProduct_image {α β M : Type*} [DecidableEq β] [AddCommGroup M]
    [Module ℂ M] (s : Finset α) (f : α → β) (hf : Set.InjOn f s) (a b : β → M) :
    ((s.image f).toList.map fun e =>
        ExteriorAlgebra.ι ℂ (a e) * ExteriorAlgebra.ι ℂ (b e)).prod =
      (s.toList.map fun e => ExteriorAlgebra.ι ℂ (a (f e)) * ExteriorAlgebra.ι ℂ (b (f e))).prod := by
  have hp := (torusFirstStep_toList_image_perm s f hf).map
    (fun e => ExteriorAlgebra.ι ℂ (a e) * ExteriorAlgebra.ι ℂ (b e))
  rw [hp.prod_eq' (List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun {x y} hx hy _ => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp hy
    exact torusFirstStep_exteriorPair_commute _ _ _ _)
    (List.pairwise_of_forall fun _ _ => trivial)), List.map_map]
  rfl

/-- On an embedded planar pattern the edge-orbit projection is injective. -/
theorem torusFirstStep_planarEdgeOrbit_injOn (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    Set.InjOn (rgPlanarEdgeOrbit T) (rgPlanarPatternEdges P : Set (HexVertex × HexVertex)) := by
  intro e he f hf h
  have he' : e ∈ P.1.1 := P.2.1.mem_toFinset.mp he
  have hf' : f ∈ P.1.1 := P.2.1.mem_toFinset.mp hf
  have heb : e.1.2 = true := P.2.2.1 e he'
  have hfb : f.1.2 = true := P.2.2.1 f hf'
  have hea := P.1.2.1 e he'
  have hfa := P.1.2.1 f hf'
  have hsupp (g : HexVertex × HexVertex) (hg : g ∈ P.1.1) :
      g.1 ∈ rgPlanarPatternSupportFinset P := by
    unfold rgPlanarPatternSupportFinset
    exact Finset.mem_biUnion.mpr ⟨g, P.2.1.mem_toFinset.mpr hg, by simp⟩
  have h1 : quotientHex (rgPeriodLattice T.basis) e.1 = quotientHex (rgPeriodLattice T.basis) f.1 := by
    have := congrArg (fun o : RGTorusEdgeOrbit T => o.1.1) h
    simpa [rgPlanarEdgeOrbit, heb, hfb] using this
  have hx : e.1 = f.1 := hi (hsupp e he') (hsupp f hf') h1
  have ho : edgeOrientation e.1 e.2 = edgeOrientation f.1 f.2 :=
    congrArg Prod.snd h
  have hy : e.2 = f.2 := by
    rw [← lozengeNeighbor_edgeOrientation hea, ← lozengeNeighbor_edgeOrientation hfa, ho, hx]
  exact Prod.ext hx hy

/-- On a black-first pattern the oriented edge recovers the edge. -/
theorem torusFirstStep_firstNodeOrientEdge_eq (P : RGPlanarPattern)
    (e : HexVertex × HexVertex) (he : e ∈ rgPlanarPatternEdges P) :
    e = (blackVertex (firstNodeOrientEdge e).1, whiteVertex (firstNodeOrientEdge e).2) := by
  have he' : e ∈ P.1.1 := P.2.1.mem_toFinset.mp he
  rcases firstNodeOrientEdge_endpoints (P.1.2.1 e he') with h | h
  · exact h
  · have hb : e.1.2 = true := P.2.2.1 e he'
    rw [h] at hb
    simp [whiteVertex] at hb

/-- The oriented edge map is injective on the edges of a pattern. -/
theorem torusFirstStep_firstNodeOrientEdge_injOn (P : RGPlanarPattern) :
    Set.InjOn firstNodeOrientEdge (rgPlanarPatternEdges P : Set (HexVertex × HexVertex)) := by
  intro e he f hf h
  rw [torusFirstStep_firstNodeOrientEdge_eq P e he, torusFirstStep_firstNodeOrientEdge_eq P f hf, h]

/-- The torus word of the projection of an embedded planar pattern and the
planar source word, relabelled by projection, have the same exterior product
up to the sign `(-1) ^ size`, for every choice of generator vectors. -/
theorem torusFirstStep_projectedPatternWord_prod (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (g : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2 → M) :
    (((firstTreePlanarSourceWord P).map (fun x => torusFirstStepImageTorusLabel T
        (quotientHex (rgPeriodLattice T.basis) x))).map fun z => ExteriorAlgebra.ι ℂ (g z)).prod =
      (-1) ^ rgPlanarPatternSize P *
        ((torusFirstTreesPatternWord (torusFirstTrees_projectPlanarPattern T P hi)).map
          fun z => ExteriorAlgebra.ι ℂ (g z)).prod := by
  let E := rgPlanarPatternEdges P
  let π := quotientHex (rgPeriodLattice T.basis)
  let lab := torusFirstStepImageTorusLabel T
  let pair (e : HexVertex × HexVertex) :=
    ExteriorAlgebra.ι ℂ (g (lab (π e.1))) * ExteriorAlgebra.ι ℂ (g (lab (π e.2)))
  have htorus : ((torusFirstTreesPatternWord (torusFirstTrees_projectPlanarPattern T P hi)).map
      fun z => ExteriorAlgebra.ι ℂ (g z)).prod = (E.toList.map pair).prod := by
    change (((E.image (rgPlanarEdgeOrbit T)).toList.flatMap torusFirstTreesPatternEdgeWord).map
      fun z => ExteriorAlgebra.ι ℂ (g z)).prod = _
    have hw : (E.image (rgPlanarEdgeOrbit T)).toList.flatMap torusFirstTreesPatternEdgeWord =
        (E.image (rgPlanarEdgeOrbit T)).toList.flatMap (fun o =>
          [((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint o).1, (0 : Fin 2)),
            ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint o).1, (1 : Fin 2))]) := rfl
    rw [hw, torusFirstStep_flatMap_pair_prod, torusFirstStep_pairProduct_image E
      (rgPlanarEdgeOrbit T) (torusFirstStep_planarEdgeOrbit_injOn T P hi)]
    apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    have he' : e ∈ P.1.1 := P.2.1.mem_toFinset.mp (Finset.mem_toList.mp he)
    have hword := torusFirstStep_planarEdgeOrbit_word T e (P.1.2.1 e he') (P.2.2.1 e he')
    unfold torusFirstTreesPatternEdgeWord at hword
    simp only [List.cons.injEq, and_true] at hword
    rw [hword.1, hword.2]
  have hplanar : (((firstTreePlanarSourceWord P).map (fun x => lab (π x))).map
      fun z => ExteriorAlgebra.ι ℂ (g z)).prod = (E.toList.map fun e => -pair e).prod := by
    change ((((E.image firstNodeOrientEdge).toList.flatMap
      (fun e => [whiteVertex e.2, blackVertex e.1])).map (fun x => lab (π x))).map
        fun z => ExteriorAlgebra.ι ℂ (g z)).prod = _
    rw [List.map_map, torusFirstStep_flatMap_pair_prod]
    simp only [Function.comp_apply]
    rw [torusFirstStep_pairProduct_image E firstNodeOrientEdge
      (torusFirstStep_firstNodeOrientEdge_injOn P)
      (fun e => g (lab (π (whiteVertex e.2)))) (fun e => g (lab (π (blackVertex e.1))))]
    apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    have heq := torusFirstStep_firstNodeOrientEdge_eq P e (Finset.mem_toList.mp he)
    have hanti := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ)
      (g (lab (π (whiteVertex (firstNodeOrientEdge e).2))))
      (g (lab (π (blackVertex (firstNodeOrientEdge e).1)))))
    have h1 : e.1 = blackVertex (firstNodeOrientEdge e).1 := congrArg Prod.fst heq
    have h2 : e.2 = whiteVertex (firstNodeOrientEdge e).2 := congrArg Prod.snd heq
    rw [hanti]
    unfold pair
    rw [h1, h2]
  rw [hplanar, htorus]
  have hneg : (E.toList.map fun e => -pair e) = (E.toList.map pair).map Neg.neg := by
    rw [List.map_map]
    rfl
  rw [hneg, List.prod_map_neg, List.length_map, Finset.length_toList, rgPlanarPatternEdges_card]

/-- The torus word label of a slot of a projected canonical patch. -/
@[expose] noncomputable def torusFirstStepProjectedSlotLabel (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (x : Fin (firstTreeCanonicalInputData L M p).1 × Bool) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2 :=
  let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
  if x.2 then ((rgBerezinCoordinateIndex T).symm (ST.white x.1).val.1, 1)
  else ((rgBerezinCoordinateIndex T).symm (ST.black x.1).val.1, 0)

/-- The canonical source word, relabelled by the projected slots, is the planar
source word relabelled by projection. -/
theorem torusFirstStep_canonicalSourceWord_map_slotLabel (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex)) :
    (firstTreeCanonicalSourceWord L M p).map (torusFirstStepProjectedSlotLabel T L M p hi) =
      (firstTreePlanarSourceWord p.1).map
        (fun x => torusFirstStepImageTorusLabel T (quotientHex (rgPeriodLattice T.basis) x)) := by
  let S := (firstTreeCanonicalInputData L M p).2.2
  have hpt (x : HexVertex) (hx : firstTreePatchVertexEquiv x ∈ firstTreePatchSupport S) :
      torusFirstStepProjectedSlotLabel T L M p hi
          ((firstTreeOriginalSlotEquiv S).symm ⟨firstTreePatchVertexEquiv x, hx⟩) =
        torusFirstStepImageTorusLabel T (quotientHex (rgPeriodLattice T.basis) x) := by
    set s := (firstTreeOriginalSlotEquiv S).symm ⟨firstTreePatchVertexEquiv x, hx⟩ with hs
    have he : firstTreeOriginalSlotPosition S s = firstTreePatchVertexEquiv x := by
      have := congrArg Subtype.val ((firstTreeOriginalSlotEquiv S).apply_symm_apply
        ⟨firstTreePatchVertexEquiv x, hx⟩)
      rw [← hs] at this
      exact this
    rcases s with ⟨i, b⟩
    cases b
    · have hx' : x = (S.black i, true) := by
        unfold firstTreeOriginalSlotPosition at he
        simp only [Bool.false_eq_true, ite_false] at he
        have h2 := congrArg Prod.snd he
        have h1 := congrArg Prod.fst he
        simp only [firstTreePatchVertexEquiv, Equiv.coe_fn_mk] at h1 h2
        refine Prod.ext ?_ h2.symm
        simpa [selectedPatchFourierCoord, Prod.ext_iff] using h1.symm
      rw [hx']
      rfl
    · have hx' : x = (S.white i, false) := by
        unfold firstTreeOriginalSlotPosition at he
        simp only [ite_true] at he
        have h2 := congrArg Prod.snd he
        have h1 := congrArg Prod.fst he
        simp only [firstTreePatchVertexEquiv, Equiv.coe_fn_mk] at h1 h2
        refine Prod.ext ?_ h2.symm
        simpa [selectedPatchFourierCoord, Prod.ext_iff] using h1.symm
      rw [hx']
      rfl
  unfold firstTreeCanonicalSourceWord
  rw [List.map_ofFn]
  apply List.ext_get
  · simp
  · intro k h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, Function.comp_apply]
    exact hpt _ _

/-- The actual torus cumulant of projected canonical inputs is the cumulant on
the patch carrier of the planar canonical source words, with the actual torus
covariance and external fields. No unit phase is chosen: the only sign is
`(-1) ^ size` for each input, from the order inside each dimer. The planar
canonical source cumulant `firstTreeCanonicalSourceCumulant` has the same form,
with the planar covariance and external fields. -/
theorem torusFirstStep_projectedCanonical_cumulant_eq_sourceWord
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (coef : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)) :
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      gaussianCovarianceJointCumulant (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
        (fun v => ((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * coef v) •
          ((firstTreeCanonicalSourceWord L M (p v)).map
            (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod) := by
  classical
  intro P ST e
  let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let ix := rgBerezinCoordinateIndex T
  let white i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).white j.2).val.1
  let black i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).black j.2).val.1
  let G := gaussianExternalGeneratorMap (d := d) white black
  let z v := ((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * coef v) •
    ((firstTreeCanonicalSourceWord L M (p v)).map
      (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod
  have hC : C.submatrix white black = torusFirstTreesPhysicalPatchCovariance ST D.cutoff y := by
    ext i j
    simp only [C, torusFirstTreesPhysicalSiteCovariance, Matrix.of_apply, Matrix.submatrix_apply,
      torusFirstTreesPhysicalPatchCovariance, white, black, ix, Equiv.apply_symm_apply]
    rfl
  have hnat := gaussianCovarianceJointCumulant_naturality C white black z
  rw [hC] at hnat
  change _ = gaussianCovarianceJointCumulant _ z
  rw [← hnat]
  congr 1
  funext v
  let field := torusFirstTreesPhysicalSiteVector T D y rB rW out
  have hG (x : Fin (n v) × Bool) :
      G (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)) =
        field (torusFirstStepProjectedSlotLabel T L M (p v) (hi v) x) := by
    let l := (firstTreePatchEnum n).symm ⟨v, x.1⟩
    rcases x with ⟨i, b⟩
    cases b
    · change (gaussianGeneratorMap white black (whiteVector l), e (⟨v, i⟩, false)) =
        field (ix.symm ((ST v).black i).val.1, 0)
      simp only [field, torusFirstTreesPhysicalSiteVector, ite_true,
        gaussianGeneratorMap_white, l, black, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v, i⟩]
      rfl
    · change (gaussianGeneratorMap white black (blackVector l), e (⟨v, i⟩, true)) =
        field (ix.symm ((ST v).white i).val.1, 1)
      simp only [field, torusFirstTreesPhysicalSiteVector, show (1 : Fin 2) ≠ 0 by decide,
        ite_false, gaussianGeneratorMap_black, l, white, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v, i⟩]
      rfl
  have hword := torusFirstStep_projectedPatternWord_prod T (p v).1 (hi v) field
  rw [← torusFirstStep_canonicalSourceWord_map_slotLabel T L M (p v) (hi v), List.map_map] at hword
  change torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v) = ExteriorAlgebra.map G (z v)
  unfold torusFirstTreesPhysicalSiteInput
  simp only [z, map_smul, map_list_prod, List.map_map]
  have hcomp : ((fun x => ExteriorAlgebra.map G x) ∘ fun x : Fin (n v) × Bool =>
      ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2))) =
      (fun z => ExteriorAlgebra.ι ℂ (field z)) ∘ torusFirstStepProjectedSlotLabel T L M (p v) (hi v) := by
    funext x
    simp only [Function.comp_apply, ExteriorAlgebra.map_apply_ι]
    rw [hG x]
  rw [hcomp, hword]
  set k := rgPlanarPatternSize (p v).1
  set W := ((torusFirstTreesPatternWord (P v)).map fun z => ExteriorAlgebra.ι ℂ (field z)).prod
  have hsm : ((-1 : GaussianExternalAlgebra _ d) ^ k * W) = ((-1 : ℂ) ^ k) • W := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  rw [hsm, smul_smul]
  congr 1
  rw [mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end TiltedIsing.Impl.RG
