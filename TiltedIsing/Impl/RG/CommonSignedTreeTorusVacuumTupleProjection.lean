-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularFibre
import Mathlib.Tactic

/-! # Projection of the complete source-rooted vacuum tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- The planar source word rooted at its first label, with a separate period
image for each of the other labelled occurrences. -/
@[expose] def vacuumLiftedSourceEdge (T : RGTorusShape) {m : ℕ}
    (e : Fin (m+1) → CoefficientRgEdge) (γ : Fin m → rgPeriodLattice T.basis)
    (j : Fin (m+1)) : CoefficientRgEdge :=
  ((e j).1 + (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 γ j).val, (e j).2)

/-- The complete planar endpoint tuple with its original source allocation.
Every free-source endpoint has an assigned source, as an unmarked free
endpoint has zero activity. The first source position is fixed. -/
abbrev VacuumPlanarTuple (T : RGTorusShape) {k m : ℕ}
    (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin k) :=
  {u : (Fin k → TorusFirstTreesPlanarInput) × (Fin m → rgPeriodLattice T.basis) //
    (∀ j, torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e u.2 j) ∈ (u.1 (owner j)).edges) ∧
      ∀ v, (u.1 v).isRight → ∃ j, owner j = v}

/-- The same small-pattern test on the planar or the torus side. -/
abbrev VacuumPlanarTupleRegular {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m : ℕ} {e : Fin (m+1) → CoefficientRgEdge}
    {owner : Fin (m+1) → Fin k} (u : VacuumPlanarTuple T e owner) : Prop :=
  ∀ v (P : RGPlanarPattern), u.val.1 v = .inl P →
    (rgPlanarPatternSize P : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)

private theorem vacuumLiftedSourceEdge_orbit (T : RGTorusShape) {m : ℕ}
    (e : Fin (m+1) → CoefficientRgEdge) (γ : Fin m → rgPeriodLattice T.basis) (j : Fin (m+1)) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e γ j)) =
      rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j)) := by
  let d := Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 γ j
  have h := lozengeNeighbor_translate d.val (blackVertex (e j).1) (e j).2
  have he : rgTranslatePlanarEdge d.val (torusFirstStepSourceEdge (e j)) =
      torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e γ j) := Prod.ext rfl h.symm
  rw [← he, torusFirstStep_periodTranslate_edgeOrbit T d _ rfl]

private theorem vacuumPlanarFree_support_injective (T : RGTorusShape)
    (p : TorusFirstTreesPlanarSourceEdge) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      ((TorusFirstTreesPlanarInput.support (.inr p)) : Set HexVertex) := by
  intro x hx y hy h
  change x ∈ ({p.val.1,p.val.2} : Finset HexVertex) at hx
  change y ∈ ({p.val.1,p.val.2} : Finset HexVertex) at hy
  have hc := ((quotientHex_eq_iff _ _ _).mp h).2
  have hp : p.val.1 = blackVertex p.val.1.1 := Prod.ext rfl p.property.2
  have ha := p.property.1
  rw [hp] at ha
  obtain ⟨i,hi⟩ := (honeycomb_adj_black_iff _ _).mp ha
  have hw : p.val.1.2 ≠ p.val.2.2 := by rw [hi, p.property.2]; change true ≠ false; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first
    | rfl
    | exact (hw hc).elim
    | exact (hw hc.symm).elim

/-- A regular planar tuple projects to the original interaction and free
source carriers, preserving every ordered source incidence and the size
threshold. No common injective chart for the union is needed here. -/
theorem vacuumPlanarTuple_existsUnique_regularProjection
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin k)
    (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner)
    (hu : VacuumPlanarTupleRegular D u) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    ∃! p : Fin k → TorusFirstTreesInput T J,
      (∀ v, ∃ hi, (p v).map id Subtype.val = (u.val.1 v).project T hi) ∧
      VacuumRegularInputs D p ∧
      (∀ j, rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val) ∈
        torusFirstTreesInputSourceEdges (p (owner j))) ∧
      ∀ v, torusFirstTreesPureSource (p v) → ∃ j, owner j = v := by
  intro J
  have hP (v : Fin k) : ∃ (p : TorusFirstTreesInput T J) (hi :
      Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((u.val.1 v).support : Set HexVertex)),
      p.map id Subtype.val = (u.val.1 v).project T hi ∧
      (∀ P : RGTorusPattern T, p = .inl P →
        (rgTorusPatternSize P : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) ∧
      torusFirstTreesInputSourceEdges p = (u.val.1 v).edges.image (rgPlanarEdgeOrbit T) ∧
      (torusFirstTreesPureSource p → ∃ j, owner j = v) := by
    cases hp : u.val.1 v with
    | inl P =>
      have hSmall := (hu v P hp).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (show 0 ≤ (T.scale : ℝ) by positivity))
      let hi := (torusFirstStep_regularPlanar_supportInjective D T hT P hSmall).2
      let q := torusFirstTrees_projectPlanarPattern T P hi
      refine ⟨.inl q, hi, rfl, ?_, rfl, ?_⟩
      · intro R hR
        rw [← Sum.inl.inj hR, torusFirstStep_projectPlanarPattern_size]
        exact hu v P hp
      · intro h
        cases h
    | inr P =>
      have hRight : (u.val.1 v).isRight := by simp [hp]
      obtain ⟨j,hj⟩ := u.property.2 v hRight
      have hmem := u.property.1 j
      rw [hj, hp] at hmem
      change torusFirstStepSourceEdge (vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.2 j) ∈
        ({P.val} : Finset (HexVertex × HexVertex)) at hmem
      have he := Finset.mem_singleton.mp hmem
      have hq : rgPlanarEdgeOrbit T P.val ∈ J := by
        have h := vacuumLiftedSourceEdge_orbit T (Subtype.val ∘ e) u.val.2 j
        rw [he] at h
        exact h.symm ▸ Finset.mem_image_of_mem _ (e j).property
      refine ⟨.inr ⟨_,hq⟩,vacuumPlanarFree_support_injective T P,rfl,?_,?_,?_⟩
      · intro _ h
        cases h
      · exact (Finset.image_singleton _ _).symm
      · exact fun _ => ⟨j,hj⟩
  choose p hi h using hP
  refine ⟨p,⟨fun v => ⟨hi v,(h v).1⟩,fun v => (h v).2.1,?_,fun v => (h v).2.2.2⟩,?_⟩
  · intro j
    rw [(h (owner j)).2.2.1]
    have he := vacuumLiftedSourceEdge_orbit T (Subtype.val ∘ e) u.val.2 j
    change _ = rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val) at he
    rw [← he]
    exact Finset.mem_image_of_mem _ (u.property.1 j)
  · intro q hq
    funext v
    obtain ⟨hqv,he⟩ := hq.1 v
    have hh := he.trans (h v).1.symm
    cases hq' : q v <;> cases hp' : p v <;> rw [hq', hp'] at hh
    · exact congrArg Sum.inl (Sum.inl.inj hh)
    · cases hh
    · cases hh
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hh))

end TiltedIsing.Impl.RG.Packet3

