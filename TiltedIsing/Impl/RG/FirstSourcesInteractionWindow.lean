-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesWindowIdentification
public import TiltedIsing.Impl.RG.FirstParameterPatterns
import Mathlib.Tactic

/-! # The actual finite family of inputs in a physical window

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.13 [`thm:bulk-first-step`]. A window contains only finitely many partial matching
patterns: their edge sets lie in the powerset of the finite Cartesian
square of its vertex set. Both thin/fat labels and the finite pure-source
family are retained. No coefficient cutoff defines this carrier.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The full input family in a physical window. This carrier includes
all canonical thin/fat inputs and every active pure edge source. -/
def firstSourceInteractionWindowInputSet (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) : Set (FirstSourceFiniteInput J) :=
  firstSourceWindowInputSet L T J window

/-- Finiteness of the actual window family, independently of its
coefficients, their values, the temperature, and the covariance. -/
theorem firstSourceInteractionWindowInputSet_finite (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    (firstSourceInteractionWindowInputSet L T J window).Finite := by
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
      simpa only [firstSourceInteractionWindowInputSet,firstSourceWindowInputSet,Set.mem_setOf_eq,firstTreeCanonicalInputData_support] using hp
    intro x hx
    apply Finset.mem_image.mpr
    exact ⟨firstTreePatchVertexEquiv x,hs (Finset.mem_image.mpr ⟨x,hx,rfl⟩),
      firstTreePatchVertexEquiv.symm_apply_apply x⟩
  | inr e =>
    exact Set.mem_union_right _ ⟨e,rfl⟩

/-- The finite source window is enumerated in full, with no order or
coefficient truncation. -/
noncomputable def firstSourceInteractionWindowInputFintype (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    Fintype (firstSourceInteractionWindowInputSet L T J window) :=
  (firstSourceInteractionWindowInputSet_finite L T J window).fintype

/-- Ordered finite index type for every actual input in the window. -/
abbrev FirstSourceInteractionWindowIndex (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :=
  Fin (@Fintype.card (firstSourceInteractionWindowInputSet L T J window)
    (firstSourceInteractionWindowInputFintype L T J window))

/-- Inclusion of the complete window enumeration into the physical
mixed-input carrier; it preserves both labels of a thin/fat pattern. -/
noncomputable def firstSourceInteractionWindowInputEmbedding (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    FirstSourceInteractionWindowIndex L T J window ↪ FirstSourceFiniteInput J := by
  letI := firstSourceInteractionWindowInputFintype L T J window
  exact (Fintype.equivFin _).symm.toEmbedding.trans (Function.Embedding.subtype _)

set_option backward.isDefEq.respectTransparency false in
theorem firstSourceInteractionWindowInputEmbedding_mem (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (i : FirstSourceInteractionWindowIndex L T J window) :
    firstSourceInteractionWindowInputEmbedding L T J window i ∈ firstSourceInteractionWindowInputSet L T J window := by
  letI := firstSourceInteractionWindowInputFintype L T J window
  simpa only [firstSourceInteractionWindowInputEmbedding,Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply,Function.Embedding.subtype_apply] using
    ((Fintype.equivFin (firstSourceInteractionWindowInputSet L T J window)).symm i).property

set_option backward.isDefEq.respectTransparency false in
/-- Every supported physical input occurs in the complete window enumeration. -/
theorem firstSourceInteractionWindowInputEmbedding_surjective (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (p : FirstSourceFiniteInput J) (hp : p ∈ firstSourceInteractionWindowInputSet L T J window) :
    ∃ i, firstSourceInteractionWindowInputEmbedding L T J window i = p := by
  letI := firstSourceInteractionWindowInputFintype L T J window
  let q : firstSourceInteractionWindowInputSet L T J window := ⟨p,hp⟩
  refine ⟨Fintype.equivFin _ q,?_⟩
  simp only [firstSourceInteractionWindowInputEmbedding,Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply,Function.Embedding.subtype_apply,Equiv.symm_apply_apply]
  rfl

/-- The interaction window imposes no condition on pure sources. -/
theorem firstSourceInteractionWindow_retains_source
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (J : Finset FirstSourceEdge)
    (window : Finset HexVertex) (e : J) :
    (Sum.inr e : FirstSourceFiniteInput J) ∈ firstSourceInteractionWindowInputSet L T J window := by
  trivial

/-- Empty interaction windows retain exactly the full finite source family.
This rules out the former disappearance of J_A at Ω = ∅. -/
theorem firstSourceWindowInputSet_empty_eq_sources
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (J : Finset FirstSourceEdge) :
    firstSourceWindowInputSet L T J ∅ =
      Set.range (Sum.inr : J → FirstSourceFiniteInput J) := by
  ext p
  cases p with
  | inl p =>
    have hne : (firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2).Nonempty := by
      rw [firstTreeCanonicalInputData_support]
      exact firstTreeCanonicalInputSupport_nonempty p
    have hn : ¬ firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 ⊆ ∅ := by
      intro h
      obtain ⟨x,hx⟩ := hne
      exact Finset.notMem_empty x (h hx)
    simp [firstSourceWindowInputSet,hne.ne_empty]
  | inr e => simp [firstSourceWindowInputSet]

/-- A finite bounding region used only in convergence estimates. Pure
sources remain present even when their endpoints lie outside Ω. -/
noncomputable def firstSourceInteractionBoundingWindow
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (J : Finset FirstSourceEdge)
    (window : Finset HexVertex) : Finset HexVertex :=
  window ∪ J.biUnion (fun e => firstTreePatchSupport (firstSourceFreePatch e))

/-- Every retained input lies in the auxiliary bounding region. -/
theorem firstSourceInteractionWindow_support_subset
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (J : Finset FirstSourceEdge)
    (window : Finset HexVertex) (p : FirstSourceFiniteInput J)
    (hp : p ∈ firstSourceInteractionWindowInputSet L T J window) :
    firstTreePatchSupport (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2 ⊆
      firstSourceInteractionBoundingWindow L T J window := by
  cases p with
  | inl q => exact fun x hx => Finset.mem_union_left _ (hp hx)
  | inr e =>
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.val,e.property,hx⟩)

/-- The actual mixed connected coefficient: only interaction supports
are restricted to Ω. Source repetitions and all source endpoints are retained
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def firstSourceInteractionWindowCoefficient
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) : ℂ :=
  if ∀ v, i.2 v ∈ firstSourceInteractionWindowInputSet L T J window then
    firstSourceCombinedLogCoefficient L T D ζ radius c site
      (firstSourceFiniteInputMap J) coefficient i U else 0

/-- The auxiliary all-support restriction dominates the corrected
interaction restriction, with no change to any retained coefficient. -/
theorem firstSourceInteractionWindowCoefficient_norm_le
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i U‖ ≤
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site
        (firstSourceFiniteInputMap J) coefficient
        (firstSourceInteractionBoundingWindow L T J window) i U‖ := by
  unfold firstSourceInteractionWindowCoefficient
  split_ifs with h
  · rw [firstSourceCombinedWindowCoefficient,if_pos (fun v =>
      firstSourceInteractionWindow_support_subset L T J window _ (h v))]
  · exact (norm_zero).trans_le (norm_nonneg _)

/-- Finiteness of the physical carrier, independently of coefficient values. -/
theorem firstSourceWindowInputSet_finite (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    (firstSourceWindowInputSet L T J window).Finite :=
  firstSourceInteractionWindowInputSet_finite L T J window

end TiltedIsing.Impl.RG
