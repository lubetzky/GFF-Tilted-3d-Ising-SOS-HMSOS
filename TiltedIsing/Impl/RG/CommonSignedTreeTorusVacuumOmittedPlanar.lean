-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarCutoffRow
import Mathlib.Tactic

/-! # Bare vacuum rows of the planar tuples outside the regular projection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The whole planar endpoint word in pair order. Every pair keeps its
black-first convention. This word also exists for endpoints whose
support does not embed in the torus. -/
@[expose] noncomputable def vacuumBarePlanarWords {k : ℕ}
    (P : Fin k → TorusFirstTreesPlanarInput) : Fin k → List HexVertex :=
  fun v => (P v).edges.toList.flatMap (fun a => [a.1,a.2])

/-- The vacuum BBF history on the actual planar occurrences. -/
abbrev VacuumBarePlanarHistory {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput) :=
  TorusFirstStepBBFCoordinateIndex (d := 0) (firstTreeInputWordFamily (vacuumBarePlanarWords P))
    (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) l).2)

/-- Evaluate a bare planar tuple at either absorbed covariance, using
the identical labelled source allocation. This is defined also on
large endpoints, with no quotient support or determinant division. -/
@[expose] noncomputable def physicalVacuumBarePlanarCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights)
    {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin k)
    (u : VacuumPlanarTuple T e owner) (h : VacuumBarePlanarHistory u.val.1) (j : Fin 2) : ℂ :=
  let word := vacuumBarePlanarWords u.val.1
  let label := firstTreeInputSlotLabel word
  let n := Fintype.card (FirstTreeInputSlot word)
  let C : Matrix (Fin n) (Fin n) ℂ := fun a d =>
    physicalVacuumNativeLatticeRow S.family S.member O j
      (torusFirstStepModeCoordinates (label a).1 - torusFirstStepModeCoordinates (label d).1)
  let marks := vacuumLiftedSourceEdge T e u.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 v)
    (sourceAllocatedDirections owner marks v)
  (Nat.factorial (m+1) : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * (∏ v, amp v) *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun l => !(label l).2) id id (fun _ => 0) ∅ h

/-- The omitted planar rows retain the first large endpoint, even when
an earlier endpoint is free and when the allocated source repeats. -/
abbrev VacuumOmittedPlanarHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin k) :=
  Σ u : VacuumPlanarTuple T e owner, VacuumBarePlanarHistory u.val.1 ×
    {v : Fin k //
      (∃ Q : RGPlanarPattern, u.val.1 v = .inl Q ∧
        min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ) ≤ rgPlanarPatternSize Q) ∧
      ∀ w : Fin k, w < v → ∀ Q : RGPlanarPattern, u.val.1 w = .inl Q →
        (rgPlanarPatternSize Q : ℝ) < min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)}

/-- The first large endpoint mark relabels the entire omitted planar set
bijectively. No term is counted once for every large endpoint. -/
noncomputable def vacuumOmittedPlanarHistoryEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin k) :
    VacuumOmittedPlanarHistory D (T := T) e owner ≃
      (Σ u : {u : VacuumPlanarTuple T e owner // ¬ VacuumPlanarTupleRegular D u},
        VacuumBarePlanarHistory u.val.val.1) := by
  let f : VacuumOmittedPlanarHistory D (T := T) e owner →
      (Σ u : {u : VacuumPlanarTuple T e owner // ¬ VacuumPlanarTupleRegular D u},
        VacuumBarePlanarHistory u.val.val.1) := fun z =>
    ⟨⟨z.1, fun hr => by
      obtain ⟨Q,hQ,hq⟩ := z.2.2.property.1
      exact (not_lt_of_ge hq) (hr z.2.2.val Q hQ)⟩,z.2.1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨u, h, mark⟩ ⟨v, h', mark'⟩ he
    have huu : u = v := congrArg (fun z => z.1.val) he
    subst v
    have he' : h = h' := eq_of_heq (Sigma.mk.inj he).2
    subst h'
    have hmark := vacuumPlanarTuple_existsUnique_firstLarge D u (f ⟨u,h,mark⟩).1.property
    have hm := hmark.unique mark.property mark'.property
    have hh : mark = mark' := Subtype.ext hm
    subst mark'
    rfl
  · rintro ⟨u,h⟩
    obtain ⟨v,hv,_⟩ := vacuumPlanarTuple_existsUnique_firstLarge D u.val u.property
    exact ⟨⟨u.val,h,⟨v,hv⟩⟩,rfl⟩

end TiltedIsing.Impl.RG.Packet3

