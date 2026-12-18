-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitIndex
import Mathlib.Tactic

/-! # Short marked contractions and separate long contractions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped Classical

/-- Telescope the selected lines at a fixed lift and keep the
residual image expansion grouped by its marked cofactor. -/
@[expose] noncomputable def vacuumShortLiftChanges
    {Γ V : Type*} [AddCommGroup Γ] [Fintype V] [LinearOrder V] {q ne : ℕ}
    (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (hist : ContractionHistory q tree.toList.length)
    (sign : ℂ) (endpoint : Fin ne → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (image : Fin q → Fin q → Γ → ℂ) (shift : V → Γ) :
    (Fin ne ⊕ Fin tree.toList.length ⊕
      ((Fin (q-tree.toList.length) × Fin (q-tree.toList.length)) × {γ : Γ // γ ≠ 0})) → ℂ :=
  let L : Matrix (Fin q) (Fin q) ℂ := fun i j => image i j (shift (b i) - shift (w j))
  let line (l : Fin tree.toList.length) := L (jetKernelOneStepHistoryBlackEmbedding hist l)
    (jetKernelOneStepHistoryWhiteEmbedding hist l)
  fun
  | .inr (.inl l) => outerBBFFirstChange tree b w hist sign endpoint endpoint C L (.inr (.inl l))
  | change => vacuumLiftedFirstChange tree b w hist sign endpoint endpoint line C image shift change

section
variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
  {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
  (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
  (O : AdaptedInfraredCutoffData) (r : ℝ)
  {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
  (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)

include hT in
/-- Reindex the bare planar fibre by the whole endpoint lift and the
relative source images attached to the given torus history. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.planarLiftEquiv
    {e : Fin (m+1) → E} (a : VacuumRegularAllocatedHistory D T (k := k+1) e) :
    a.Lifts hT ≃
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) a.1 // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT e a.1 u = a.2.1} :=
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  vacuumRegularPlanarTupleFibreEquiv D T hT e a.1 a.2.1 R.endpoint R.embedded R.projects
    R.small R.source R.incident R.aligned

/-- Torus cutoff row with all selected lines and its own interpolated
residual determinant. Its geometry uses `shortestLift`. -/
@[expose] noncomputable def physicalVacuumRegularTorusTreeRow : ℂ :=
  physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist
    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j) e a.outer a.1

/-- Plane cutoff row with its own interpolated residual determinant. -/
@[expose] noncomputable def physicalVacuumRegularPlaneTreeRow (u : a.Lifts hT) : ℂ :=
  physicalVacuumPlanarCutoffRow D β ξ hT cut S O e a.1 a.2.1 a.2.2
    (VacuumRegularAllocatedHistory.planarLiftEquiv D hT a u) j

/-- A short residual mark uses the principal selected lines.
A short line mark telescopes the full torus selected lines against
the principal lines, with the intact torus determinant. -/
@[expose] noncomputable def physicalVacuumRegularShortTreeRow (u : a.Lifts hT) :
    a.Change → ℂ :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let tree := i.2.2.1.val
  let hist := i.2.2.2.1.val
  let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
    (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
  let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
  let image b w (γ : rgPeriodLattice T.basis) :=
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
  let alloc v := sourceDirectionalDerivative
    (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) (i.1 v)) 0
  vacuumShortLiftChanges tree f.blackVertex f.whiteVertex hist
    (physicalVacuumOrderSign (m+1) i) alloc C image u.val.1

end

/-- Signed rows of the split vacuum defect. At each cutoff the torus
long sum and the plane long sum are evaluated with their original
unmixed contractions before their opposite signs are applied. -/
@[expose] noncomputable def physicalVacuumTreeSplitRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E) :
    PhysicalVacuumTreeSplitIndex D hT e k → ℂ
  | .short j a _ change => (if j = 1 then 1 else -1) *
      physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a (a.shortestLift hT) change
  | .longTorus j a _ => (if j = 1 then 1 else -1) *
      physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a
  | .longPlane j a u _ => (if j = 1 then -1 else 1) *
      physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j a u
  | .exceptional i owner hi endpoint change =>
    physicalVacuumFirstChangeRow D β ξ hT G cut S O r e
      (.exceptional i owner hi endpoint change)
  | .omitted owner row =>
    physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (.omitted owner row)

end TiltedIsing.Impl.RG.Packet3

