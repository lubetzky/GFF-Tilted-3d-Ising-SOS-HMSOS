-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleProjection
import Mathlib.Tactic

/-! # Global reindexing of planar vacuum tuples with a fixed allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Regular original torus tuples carrying every allocated source.
The torus labels are retained even when several source positions have
the same image. A free input with no allocated label has zero activity. -/
abbrev VacuumRegularTorusAllocatedTuple
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin k) :=
  {p : Fin k → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) //
    VacuumRegularInputs D p ∧
      (∀ j, rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val) ∈
        torusFirstTreesInputSourceEdges (p (owner j))) ∧
      ∀ v, torusFirstTreesPureSource (p v) → ∃ j, owner j = v}

/-- The projection of all regular planar vacuum tuples into the finite
original torus input carrier. The first source is already pinned before
the projection. -/
@[expose] noncomputable def vacuumRegularPlanarTupleProject
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin k)
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u}) :
    VacuumRegularTorusAllocatedTuple D T e owner :=
  let h := (vacuumPlanarTuple_existsUnique_regularProjection D T hT e owner u.val u.property).exists
  ⟨h.choose, h.choose_spec.2⟩

/-- A regular projected tuple is characterized by the complete endpoint
fibres, with the interaction and free-source tags preserved. -/
theorem vacuumRegularPlanarTupleProject_eq_iff
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin k)
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u})
    (p : VacuumRegularTorusAllocatedTuple D T e owner) :
    vacuumRegularPlanarTupleProject D T hT e owner u = p ↔
      ∀ v, ∃ hi, (p.val v).map id Subtype.val = (u.val.val.1 v).project T hi := by
  let h := vacuumPlanarTuple_existsUnique_regularProjection D T hT e owner u.val u.property
  constructor
  · rintro rfl
    exact h.exists.choose_spec.1
  · intro hp
    exact Subtype.ext (h.unique h.exists.choose_spec ⟨hp,p.property⟩)

/-- The omitted planar tuples have a unique first large interaction
endpoint in the original order. This witness is available before
the contraction or the size estimate. -/
theorem vacuumPlanarTuple_existsUnique_firstLarge
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m : ℕ} {e : Fin (m+1) → CoefficientRgEdge}
    {owner : Fin (m+1) → Fin k} (u : VacuumPlanarTuple T e owner)
    (hu : ¬ VacuumPlanarTupleRegular D u) :
    ∃! v : Fin k,
      (∃ P : RGPlanarPattern, u.val.1 v = .inl P ∧
        min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) ≤ rgPlanarPatternSize P) ∧
      ∀ w : Fin k, w < v → ∀ P : RGPlanarPattern, u.val.1 w = .inl P →
        (rgPlanarPatternSize P : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) := by
  let small (v : Fin k) := ∀ P : RGPlanarPattern, u.val.1 v = .inl P →
    (rgPlanarPatternSize P : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)
  let large := (Finset.univ : Finset (Fin k)).filter fun v => ¬ small v
  have hlarge : large.Nonempty := by
    obtain ⟨v,hv⟩ := not_forall.mp hu
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  let v := large.min' hlarge
  have hv := (Finset.mem_filter.mp (large.min'_mem hlarge)).2
  have hsm (w : Fin k) (hw : w < v) : small w := by
    by_contra h
    exact (not_lt_of_ge (large.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) hw
  refine ⟨v, ⟨?_,hsm⟩,?_⟩
  · obtain ⟨P,hP⟩ := not_forall.mp hv
    exact ⟨P, of_not_imp hP, le_of_not_gt (not_imp.mp hP).2⟩
  · rintro w ⟨⟨P,hP,hN⟩, hw⟩
    have h : ¬ small w := fun hs => (not_lt_of_ge hN) (hs P hP)
    refine le_antisymm ?_ (large.min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact le_of_not_gt (fun hvw => hv (hw v hvw))

/-- Reindex all regular planar tuples at the same connected order and
allocation by the complete family of original torus tuples. This
sums over the relative source image jointly with the endpoint lifts.
Each fibre is specified by projection of the whole endpoint tuple.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem vacuumRegularPlanarTuples_hasSum_of_fibreSums
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin k) :
    let R := {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u}
    let P := vacuumRegularPlanarTupleProject D T hT e owner
    let I := VacuumRegularTorusAllocatedTuple D T e owner
    ∀ (f : R → ℂ) (a : I → ℂ),
      (∀ p : I, let F := {u : R // P u = p}
        Summable (fun u : F => ‖f u.val‖) ∧ HasSum (fun u : F => f u.val) (a p)) →
      Summable (fun u : R => ‖f u‖) ∧ HasSum f (∑ p : I, a p) := by
  intro R P I f a h
  let Ω := Σ p : I, {u : R // P u = p}
  let eqv := Equiv.sigmaFiberEquiv P
  let g (z : Ω) := f z.2.val
  have hs : Summable (fun z : Ω => ‖g z‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun p => (h p).1, Summable.of_finite⟩
  have hg : HasSum g (∑ p : I, a p) := by
    apply hs.of_norm.hasSum_iff.mpr
    rw [hs.of_norm.tsum_sigma, tsum_fintype]
    exact Finset.sum_congr rfl fun p _ => (h p).2.tsum_eq
  exact ⟨eqv.summable_iff.mp hs, eqv.hasSum_iff.mp hg⟩

end TiltedIsing.Impl.RG.Packet3

