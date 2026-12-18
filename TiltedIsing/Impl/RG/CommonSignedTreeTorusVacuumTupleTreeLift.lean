-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleFubini
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularPrincipal
import Mathlib.Tactic

/-! # Selected tree images on the complete allocated vacuum carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- A regular allocated torus tuple has full lifts of its endpoints and
one source incidence for each assigned direction. This choice uses
geometry and preserves the original owner of every label. -/
theorem vacuumRegularTorusTuple_exists_reference
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner) :
    ∃ (P : Fin (k+1) → TorusFirstTreesPlanarInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex)),
      (∀ v, (p.val v).map id Subtype.val = (P v).project T (hi v)) ∧
      (∀ v Q, P v = .inl Q →
        (rgPlanarPatternSize Q : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) ∧
      ∃ a : Fin (m+1) → CoefficientRgEdge,
        (∀ j, torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges) ∧
        ∀ j, (a j).2 = (e j).val.2 ∧ (a j).1 - (e j).val.1 ∈ rgPeriodLattice T.basis := by
  have h (v : Fin (k+1)) :
      ∃ (P : TorusFirstTreesPlanarInput)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex)),
        (p.val v).map id Subtype.val = P.project T hi ∧
        ∀ Q, P = .inl Q → (rgPlanarPatternSize Q : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    cases he : p.val v with
    | inl Q =>
      obtain ⟨q, hi, hp, _, hsmall, _⟩ :=
        lastMode_movingVacuum_regularLift_of_small D hT Q (p.property.1 v Q he)
      exact ⟨.inl q, hi, congrArg Sum.inl hp.symm, fun Q' hQ => (Sum.inl.inj hQ) ▸ hsmall⟩
    | inr Q =>
      obtain ⟨a, ha, hi⟩ := freeInput_exists_lift T Q.val
      exact ⟨.inr a, hi, congrArg Sum.inr ha.symm, fun _ h => (Sum.inr_ne_inl h).elim⟩
  choose P hi hP using h
  have hmark (j : Fin (m+1)) :
      rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val) ∈
        (P (owner j)).edges.image (rgPlanarEdgeOrbit T) := by
    rw [← inputSourceEdges_eq_liftOrbits T (p.val (owner j)) (P (owner j)) (hi (owner j))
      (hP (owner j)).1]
    exact p.property.2.1 j
  obtain ⟨a, ha, _⟩ := vacuumSourceIncidence_exists_unique_of_embedded T P hi
    (Subtype.val ∘ e) owner hmark
  exact ⟨P, hi, fun v => (hP v).1, fun v => (hP v).2, a, fun j => (ha j).1, fun j => (ha j).2⟩

/-- The smallness test is preserved by a full endpoint projection. -/
theorem vacuumPlanarEndpoint_small_of_projection
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    {k : ℕ} (p : Fin k → TorusFirstTreesInput T J) (Q : Fin k → TorusFirstTreesPlanarInput)
    (hp : VacuumRegularInputs D p)
    (hQ : ∀ v, ∃ hi, (p v).map id Subtype.val = (Q v).project T hi)
    (v : Fin k) (R : RGPlanarPattern) (he : Q v = .inl R) :
    (rgPlanarPatternSize R : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) := by
  obtain ⟨hi, hproj⟩ := hQ v
  revert hi
  rw [he]
  intro hi hproj
  let R' := torusFirstTrees_projectPlanarPattern T R hi
  have hpv : p v = .inl R' := by
    cases hv : p v <;> rw [hv] at hproj
    · exact congrArg Sum.inl (Sum.inl.inj hproj)
    · cases hproj
  rw [← torusFirstStep_projectPlanarPattern_size T R hi]
  exact hp v R' hpv

/-- An endpoint tagged as free on the plane projects to a free endpoint. -/
theorem vacuumPlanarEndpoint_free_of_projection
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T J) (Q : TorusFirstTreesPlanarInput)
    (hQ : ∃ hi, p.map id Subtype.val = Q.project T hi) (h : Q.isRight) :
    torusFirstTreesPureSource p := by
  obtain ⟨hi, hp⟩ := hQ
  cases Q with
  | inl P => cases h
  | inr a =>
    cases p with
    | inl P => cases hp
    | inr b => rfl

/-- Reindex a complete regular allocated fibre using any of its reference
endpoint lifts. The owners of the sources, the full interaction lifts and
the relative period images are carried by the map. -/
@[expose] noncomputable def vacuumRegularPlanarTupleFibreEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p.val v).map id Subtype.val = (P v).project T (hi v))
    (hsize : ∀ v Q, P v = .inl Q →
      (rgPlanarPatternSize Q : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : Fin (m+1) → CoefficientRgEdge)
    (ha : ∀ j, torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges)
    (hs : ∀ j, (a j).2 = (e j).val.2 ∧ (a j).1 - (e j).val.1 ∈ rgPeriodLattice T.basis) :
    VacuumSourceLifts (rgPeriodLattice T.basis) owner (fun j => ⟨(a j).1 - (e j).val.1,(hs j).2⟩) ≃
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT e owner u = p} := by
  let lift := vacuumAllocatedPlanarFibreEquiv D T hT P hi hsize (Subtype.val ∘ e) a owner ha hs
  refine lift.trans (Equiv.ofBijective ?_ ?_)
  · intro u
    let Q (v : Fin (k+1)) := (u.val.1 v).val
    have hQ (v : Fin (k+1)) : ∃ hi', (p.val v).map id Subtype.val = (Q v).project T hi' := by
      obtain ⟨hi', he⟩ := (u.val.1 v).property
      exact ⟨hi', (hproj v).trans he.symm⟩
    have hfree (v : Fin (k+1)) (hv : (Q v).isRight) : ∃ j, owner j = v :=
      p.property.2.2 v (vacuumPlanarEndpoint_free_of_projection (p.val v) (Q v) (hQ v) hv)
    let u' : VacuumPlanarTuple T (Subtype.val ∘ e) owner := ⟨(Q,u.val.2),u.property,hfree⟩
    let u'' : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} :=
      ⟨u', vacuumPlanarEndpoint_small_of_projection D p.val Q p.property.1 hQ⟩
    exact ⟨u'', (vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u'' p).mpr hQ⟩
  · constructor
    · intro u v he
      have he' := congrArg (fun z => z.val.val.val) he
      change ((fun i => (u.val.1 i).val), u.val.2) =
        ((fun i => (v.val.1 i).val), v.val.2) at he'
      apply Subtype.ext
      apply Prod.ext
      · exact funext fun i => Subtype.ext (congrFun (congrArg Prod.fst he') i)
      · exact congrArg (fun z : (Fin (k+1) → TorusFirstTreesPlanarInput) ×
          (Fin m → rgPeriodLattice T.basis) => z.2) he'
    · intro u
      have hQ := (vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u.val p).mp u.property
      let Q (v : Fin (k+1)) :
          {R : TorusFirstTreesPlanarInput // ∃ hR, R.project T hR = (P v).project T (hi v)} :=
        ⟨u.val.val.val.1 v, (hQ v).choose, (hQ v).choose_spec.symm.trans (hproj v)⟩
      exact ⟨⟨(Q,u.val.val.val.2),u.val.val.property.1⟩, Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩

/-- The fibre equivalence evaluates to the complete translated input tuple
and the original relative source images. -/
theorem vacuumRegularPlanarTupleFibreEquiv_apply
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p.val v).map id Subtype.val = (P v).project T (hi v))
    (hsize : ∀ v Q, P v = .inl Q →
      (rgPlanarPatternSize Q : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : Fin (m+1) → CoefficientRgEdge)
    (ha : ∀ j, torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges)
    (hs : ∀ j, (a j).2 = (e j).val.2 ∧ (a j).1 - (e j).val.1 ∈ rgPeriodLattice T.basis)
    (u : VacuumSourceLifts (rgPeriodLattice T.basis) owner
      (fun j => ⟨(a j).1 - (e j).val.1,(hs j).2⟩)) :
    (vacuumRegularPlanarTupleFibreEquiv D T hT e owner p P hi hproj hsize a ha hs u).val.val.val =
      ((fun v => lastModeUVTranslateInput (u.val.1 v).val (P v)),u.val.2) :=
  rfl

/-- Complete the common lift for every original regular allocated tuple.
Each compatible contraction tree on that tuple can supply its own
orientation of the selected lines. Every planar tuple in the projection
fibre occurs once, with its complete endpoint projections and its
relative source images. -/
noncomputable def vacuumRegularPlanarTupleTreeLiftEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner)
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (left : Fin tree.toList.length → Fin (k+1)) :
    (Fin tree.toList.length → rgPeriodLattice T.basis) ≃
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT e owner u = p} := by
  let h := vacuumRegularTorusTuple_exists_reference D T hT e owner p
  let P := h.choose
  let hi := h.choose_spec.choose
  have hproj := h.choose_spec.choose_spec.1
  have hsize := h.choose_spec.choose_spec.2.1
  let a := h.choose_spec.choose_spec.2.2.choose
  have ha := h.choose_spec.choose_spec.2.2.choose_spec.1
  have hs := h.choose_spec.choose_spec.2.2.choose_spec.2
  exact (vacuumSourceLifts_equiv tree htree left owner
    (fun j => ⟨(a j).1 - (e j).val.1,(hs j).2⟩)).symm.trans
    (vacuumRegularPlanarTupleFibreEquiv D T hT e owner p P hi hproj hsize a ha hs)

/-- The balanced choices and compatible contractions on one original
torus endpoint tuple, for the vacuum outgoing coordinate. -/
abbrev VacuumTorusTupleHistory
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) :=
  TorusFirstStepBBFCoordinateIndex (d := 0)
    (firstTreeInputWordFamily (physicalTorusOuterWords p))
    (fun j => (firstTreeInputSlotLabel (physicalTorusOuterWords p) j).2 != 0)

/-- Simultaneously reindex all regular compatible vacuum histories at
one connected order and allocation. The complete planar tuple and its
relative source images determine the original quotient tuple. The
dependent colour choice, tree and contraction history are the ones
over that tuple on both sides. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
noncomputable def vacuumRegularPlanarHistoriesTreeLiftEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) :
    let I := VacuumRegularTorusAllocatedTuple D T e owner
    let R := {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u}
    let P := vacuumRegularPlanarTupleProject D T hT e owner
    let H (p : I) := VacuumTorusTupleHistory p.val
    (Σ p : I, Σ h : H p, Fin h.2.1.val.toList.length → rgPeriodLattice T.basis) ≃
      Σ u : R, H (P u) := by
  intro I R P H
  let F (p : I) := {u : R // P u = p}
  let fibre (p : I) (h : H p) :
      (Fin h.2.1.val.toList.length → rgPeriodLattice T.basis) ≃ F p := by
    let word := physicalTorusOuterWords p.val
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel word j).2 != 0) h.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.1.property)
    exact vacuumRegularPlanarTupleTreeLiftEquiv D T hT e owner p h.2.1.val h.2.1.property
      (f.blackVertex ∘ jetKernelOneStepHistoryBlackEmbedding h.2.2.1.val)
  let regroup (p : I) : (Σ _ : H p, F p) ≃ (Σ _ : F p, H p) :=
    (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
  exact (Equiv.sigmaCongrRight (fun p => (Equiv.sigmaCongrRight (fibre p)).trans (regroup p))).trans
    ((Equiv.sigmaAssoc (fun p (_ : F p) => H p)).symm.trans
      (Equiv.sigmaCongr (Equiv.sigmaFiberEquiv P)
        (fun z => Equiv.cast (congrArg H z.2.property.symm))))

end TiltedIsing.Impl.RG.Packet3

