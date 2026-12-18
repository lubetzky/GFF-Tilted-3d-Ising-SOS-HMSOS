-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSupportAggregation
public import TiltedIsing.Impl.RG.FirstParameterPatterns
import Mathlib.Tactic

/-! # The actual finite family of inputs in a physical window

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. A window contains only finitely many partial matching
patterns: their edge sets lie in the powerset of the finite Cartesian
square of its vertex set. Both thin/fat labels and the finite pure-source
family are retained. No coefficient cutoff defines this carrier.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- All planar RG patterns supported in a finite set form a finite set. -/
theorem firstSource_patterns_in_window_finite (U : Finset HexVertex) :
    {P : RGPlanarPattern | rgPlanarPatternSupportFinset P ⊆ U}.Finite := by
  apply Set.Finite.of_finite_image (f := rgPlanarPatternEdges) _ firstNodePatternEdges_injective.injOn
  apply (U.product U).powerset.finite_toSet.subset
  rintro _ ⟨P,hP,rfl⟩
  apply Finset.mem_powerset.mpr
  intro e he
  exact Finset.mem_product.mpr
    ⟨hP (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩),
      hP (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩)⟩

/-- Auxiliary family restricting all input supports, used only for
absolute-convergence estimates. The physical carrier is `firstSourceWindowInputSet`. -/
def firstSourceSupportedWindowInputSet (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) : Set (FirstSourceFiniteInput J) :=
  {p | firstTreePatchSupport (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2 ⊆ window}

/-- Actual interaction-window carrier (Theorem 5.13 [`thm:bulk-first-step`]).
Only interaction-pattern supports are restricted. Every pure source in J
is retained, even when Ω is empty. -/
def firstSourceWindowInputSet (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) : Set (FirstSourceFiniteInput J) :=
  {p | match p with
    | .inl q => firstTreePatchSupport (firstTreeCanonicalInputData L T q).2.2 ⊆ window
    | .inr _ => True}

/-- Pure sources do not depend on the interaction window. -/
theorem firstSourceWindowInputSet_source_mem (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) (e : J) :
    (Sum.inr e : FirstSourceFiniteInput J) ∈ firstSourceWindowInputSet L T J window := by
  trivial

/-- Finiteness of the actual window family, independently of its
coefficients, their values, the temperature, and the covariance. -/
theorem firstSourceSupportedWindowInputSet_finite (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    (firstSourceSupportedWindowInputSet L T J window).Finite := by
  let U := window.image firstTreePatchVertexEquiv.symm
  have hpat := firstSource_patterns_in_window_finite U
  have hcan : {p : FirstTreeCanonicalInput | rgPlanarPatternSupportFinset p.1 ⊆ U}.Finite :=
    (hpat.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
      (fun p hp => ⟨hp,Set.mem_univ _⟩)
  have hf := (hcan.image (Sum.inl : FirstTreeCanonicalInput → FirstSourceFiniteInput J)).union
    (Set.finite_range (Sum.inr : {e // e ∈ J} → FirstSourceFiniteInput J))
  apply hf.subset
  intro p hp
  cases p with
  | inl p =>
    apply Set.mem_union_left
    refine ⟨p,?_,rfl⟩
    have hs : (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv ⊆ window := by
      simpa only [firstSourceSupportedWindowInputSet,Set.mem_setOf_eq,firstSourceFiniteInputMap,
        Sum.map_inl,id_eq,firstSourceCombinedData,firstTreeCanonicalInputData_support] using hp
    intro x hx
    apply Finset.mem_image.mpr
    exact ⟨firstTreePatchVertexEquiv x,hs (Finset.mem_image.mpr ⟨x,hx,rfl⟩),
      firstTreePatchVertexEquiv.symm_apply_apply x⟩
  | inr e =>
    exact Set.mem_union_right _ ⟨e,rfl⟩

/-- The finite source window is enumerated in full, with no order or
coefficient truncation. -/
noncomputable def firstSourceSupportedWindowInputFintype (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    Fintype (firstSourceSupportedWindowInputSet L T J window) :=
  (firstSourceSupportedWindowInputSet_finite L T J window).fintype

/-- Ordered finite index type for every actual input in the window. -/
abbrev FirstSourceSupportedWindowIndex (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :=
  Fin (@Fintype.card (firstSourceSupportedWindowInputSet L T J window)
    (firstSourceSupportedWindowInputFintype L T J window))

/-- Inclusion of the complete window enumeration into the physical
mixed-input carrier; it preserves both labels of a thin/fat pattern. -/
noncomputable def firstSourceSupportedWindowInputEmbedding (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    FirstSourceSupportedWindowIndex L T J window ↪ FirstSourceFiniteInput J := by
  letI := firstSourceSupportedWindowInputFintype L T J window
  exact (Fintype.equivFin _).symm.toEmbedding.trans (Function.Embedding.subtype _)

set_option backward.isDefEq.respectTransparency false in
theorem firstSourceSupportedWindowInputEmbedding_mem (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (i : FirstSourceSupportedWindowIndex L T J window) :
    firstSourceSupportedWindowInputEmbedding L T J window i ∈ firstSourceSupportedWindowInputSet L T J window := by
  letI := firstSourceSupportedWindowInputFintype L T J window
  simpa only [firstSourceSupportedWindowInputEmbedding,Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply,Function.Embedding.subtype_apply] using
    ((Fintype.equivFin (firstSourceSupportedWindowInputSet L T J window)).symm i).property

set_option backward.isDefEq.respectTransparency false in
/-- Every supported physical input occurs in the complete window enumeration. -/
theorem firstSourceSupportedWindowInputEmbedding_surjective (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (p : FirstSourceFiniteInput J) (hp : p ∈ firstSourceSupportedWindowInputSet L T J window) :
    ∃ i, firstSourceSupportedWindowInputEmbedding L T J window i = p := by
  letI := firstSourceSupportedWindowInputFintype L T J window
  let q : firstSourceSupportedWindowInputSet L T J window := ⟨p,hp⟩
  refine ⟨Fintype.equivFin _ q,?_⟩
  simp only [firstSourceSupportedWindowInputEmbedding,Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply,Function.Embedding.subtype_apply,Equiv.symm_apply_apply]
  rfl

end TiltedIsing.Impl.RG
