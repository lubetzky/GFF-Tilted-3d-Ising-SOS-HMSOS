-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialTupleLabels

/-! # The labels in an embedded marked tuple fibre -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped Classical

/-- A planar vertex projects to the given finite vertex within a specified
chart. The projection keeps the interaction and bare-source branches. -/
@[expose] def MovingSourceInputProjectsInChart
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} (S : Set HexVertex)
    (p : RGPlanarPattern ⊕ FirstSourceEdge) (q : TorusFirstTreesInput T J) : Prop :=
  match p with
  | .inl P => (rgPlanarPatternSupportFinset P : Set HexVertex) ⊆ S ∧
      ∃ hi, q = .inl (torusFirstTrees_projectPlanarPattern T P hi)
  | .inr e => (torusFirstStepSourceEdge e).1 ∈ S ∧
      ∃ he, q = .inr ⟨rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e), he⟩

/-- In an injective chart a specified finite vertex has at most one
physical planar vertex above it, before the interaction labels are
attached (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem MovingSourceInputProjectsInChart.unique
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    {p p' : RGPlanarPattern ⊕ FirstSourceEdge} {q : TorusFirstTreesInput T J}
    (h : MovingSourceInputProjectsInChart S p q)
    (h' : MovingSourceInputProjectsInChart S p' q) : p = p' := by
  cases p with
  | inl P =>
    obtain ⟨hP, hi, rfl⟩ := h
    cases p' with
    | inl P' =>
      obtain ⟨hP', hi', he⟩ := h'
      exact congrArg Sum.inl
        ((torusFirstTrees_projectPlanarPattern_eq_iff_of_joint_chart T P P'
          hS hP hP' hi hi').mp (Sum.inl.inj he))
    | inr e =>
      obtain ⟨_, _, he⟩ := h'
      cases he
  | inr e =>
    obtain ⟨heS, hi, rfl⟩ := h
    cases p' with
    | inl P =>
      obtain ⟨_, _, he⟩ := h'
      cases he
    | inr f =>
      obtain ⟨hfS, hf, he⟩ := h'
      exact congrArg Sum.inr
        ((torusFirstStep_projectedSourceOrbit_eq_iff T hS e f heS hfS).mp
          (congrArg Subtype.val (Sum.inr.inj he)))

/-- The fibre of the physical vertex map is precisely its actual labels. -/
@[expose] def movingSourceVertexLabelEquiv (p : RGPlanarPattern ⊕ FirstSourceEdge) :
    MovingSourceVertexLabels p ≃
      {x : FirstSourceCombinedInput // x.map Prod.fst id = p} := by
  cases p with
  | inl P =>
    refine
      { toFun := fun b => ⟨.inl (P, b), rfl⟩
        invFun := fun x => x.val.elim Prod.snd (fun _ => false)
        left_inv := fun _ => rfl
        right_inv := ?_ }
    rintro ⟨x, hx⟩
    cases x with
    | inl a =>
      have h := Sum.inl.inj hx
      exact Subtype.ext (congrArg (fun R => Sum.inl (R, a.2)) h.symm)
    | inr e => cases hx
  | inr e =>
    refine
      { toFun := fun _ => ⟨.inr e, rfl⟩
        invFun := fun _ => ()
        left_inv := fun b => by
          change @Eq Unit () b
          cases b
          rfl
        right_inv := ?_ }
    rintro ⟨x, hx⟩
    cases x with
    | inl a => cases hx
    | inr f => exact Subtype.ext (congrArg Sum.inr (Sum.inr.inj hx).symm)

/-- For a finite tuple and a given lift in an injective joint chart, the
labelled planar fibre is the product of its individual label sets.
At a fixed finite order this fibre is finite.
A prescribed marked slot is preserved by keeping the ordered tuple
index fixed (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def movingSourceTupleChartFibreEquiv
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {ι : Type*} {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (p : ι → RGPlanarPattern ⊕ FirstSourceEdge) (q : ι → TorusFirstTreesInput T J)
    (h : ∀ j, MovingSourceInputProjectsInChart S (p j) (q j)) :
    (∀ j, MovingSourceVertexLabels (p j)) ≃
      {x : ι → FirstSourceCombinedInput //
        ∀ j, MovingSourceInputProjectsInChart S ((x j).map Prod.fst id) (q j)} :=
  (Equiv.piCongrRight (fun j => movingSourceVertexLabelEquiv (p j))).trans
    (Equiv.subtypePiEquivPi.symm.trans (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun hx j => hx j ▸ h j, fun hx j => (hx j).unique hS (h j)⟩)))

/-- Reindex the actual signed marked term on an embedded quotient fibre
by its slot labels. The reindexing keeps the distinguished slot, the
ordinary factors at all other slots and the factorial in the unit term. -/
theorem movingSourceTupleChartFibre_sum_marked
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (y : ι) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : FirstSourceEdge) {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → RGPlanarPattern ⊕ FirstSourceEdge)
    (v : Fin (r + 1)) (probe : Algebra d → ℂ)
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (q : Fin (r + 1) → TorusFirstTreesInput T J)
    (h : ∀ j, MovingSourceInputProjectsInChart S (p j) (q j)) :
    let B (j : Fin (r + 1)) := MovingSourceVertexLabels (p j)
    let Fib := {x : Fin (r + 1) → FirstSourceCombinedInput //
      ∀ j, MovingSourceInputProjectsInChart S ((x j).map Prod.fst id) (q j)}
    let E := movingSourceTupleChartFibreEquiv hS p q h
    letI : Fintype Fib := Fintype.ofEquiv (∀ j, B j) E
    (∑ x : Fib, ((∏ j ∈ Finset.univ.erase v, MvPowerSeries.constantCoeff
        (movingSourceVertexSeries Q K.weights (x.val j))) *
        MvPowerSeries.coeff (Finsupp.single e 1) (movingSourceVertexSeries Q K.weights (x.val v))) *
        probe (movingFirstSourceUnitTerm L M K y site ⟨r, x.val⟩)) =
      (∏ j, ∑ b : B j, movingSourceMarkedSlotCoefficient Q K.weights e (decide (j = v)) (p j) b) *
        probe (movingFirstSourceUnitTerm L M K y site
          ⟨r, fun j => movingSourceLabelInput (p j) false⟩) := by
  intro B Fib E
  letI : Fintype Fib := Fintype.ofEquiv (∀ j, B j) E
  rw [← movingFirstSourceMarkedTuple_sum_labels Q K y L M e site p v probe]
  symm
  apply Fintype.sum_equiv E
  intro b
  rw [movingSourceMarkedSlotCoefficient_prod]
  have hx (j : Fin (r + 1)) : (E b).val j =
      movingSourceLabelInput (p j) (movingSourceVertexLabel (p j) (b j)) := by
    change (movingSourceVertexLabelEquiv (p j) (b j)).val = _
    have hlabel (a : RGPlanarPattern ⊕ FirstSourceEdge) (tag : MovingSourceVertexLabels a) :
        (movingSourceVertexLabelEquiv a tag).val =
          movingSourceLabelInput a (movingSourceVertexLabel a tag) := by
      cases a <;> rfl
    exact hlabel (p j) (b j)
  rw [funext hx]

end TiltedIsing.Impl.RG
