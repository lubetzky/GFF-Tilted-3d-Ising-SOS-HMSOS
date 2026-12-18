-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAllocatedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows

/-! # Named short marks and native long contractions for the retained fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

namespace PhysicalFieldRegularAllocatedHistory

variable {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
  {T : RGTorusShape} (hT : T ∈ D.tori)
  {E : Finset CoefficientRgEdge} {k m n : ℕ} {word : Fin (m+1) → E}
  (a : PhysicalFieldRegularAllocatedHistory D T word k n)

/-- Marks on a short field history are carried by the original endpoints,
selected lines and residual entries. The emitted assignment is fixed by
the enclosing history. -/
abbrev Change :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let t := i.2.2.1.val.toList.length
  let R := Fin (firstTreeRoleCount role .fastBlack - t)
  Fin (k+1) ⊕ Fin t ⊕ ((R × R) × {γ : rgPeriodLattice T.basis // γ ≠ 0})

/-- On a regular fibre, the short history keeps its first change. The
long branches keep one original torus row and all long planar lifts,
respectively. -/
abbrev SplitIndex :=
  ({z : Unit // a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4} × a.Change) ⊕
    ({z : Unit // ¬a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4} ⊕
      {u : a.Lifts hT // ¬a.treeLength hT u < vacuumTreeSystole T / 4})

end PhysicalFieldRegularAllocatedHistory

section
variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
  {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
  (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
  (O : AdaptedInfraredCutoffData) (r : ℝ)
  {E : Finset CoefficientRgEdge} {k m : ℕ} {word : Fin (m+1) → E}
  (j : Fin 2) (U : Finset (Fin (2*G.modes)))
  (a : PhysicalFieldRegularAllocatedHistory D T word k G.modes)

/-- The named torus field row uses the physical site Gaussian at the
given cutoff and retains its complete determinant. -/
@[expose] noncomputable def physicalFieldRegularTorusTreeRow : ℂ :=
  physicalTorusFieldAllocatedCutoffRow D β ξ hT cut G.twist
    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j) word
    (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) U a.outer a.1

/-- The regular plane row evaluates the unphased endpoint amplitudes and
unmixed plane covariance on the complete lift. Each outgoing coefficient
is expressed in that same planar gauge at its own lifted position. -/
@[expose] noncomputable def physicalFieldRegularPlaneTreeRow (u : a.Lifts hT) : ℂ :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let es := firstTreeRoleExternalSlot role i.2.1.property
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  let pos := a.liftedSlot hT u
  let marks (l : Fin (m+1)) : CoefficientRgEdge :=
    ((word l).val.1 + (Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 u.val.2 l).val,
      (word l).val.2)
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights
    (lastModeUVTranslateInput (u.val.1 v).val (R.endpoint v)) (sourceAllocatedDirections a.1 marks v)
  let C : Matrix _ _ ℂ := fun b w => physicalVacuumNativeLatticeRow S.family S.member O j
    (torusFirstStepModeCoordinates (pos (bs b)) - torusFirstStepModeCoordinates (pos (ws w)))
  let gauge l := if (slots (es l)).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (pos (es l))
    else torusFirstTreesWhiteSiteGauge G.twist (pos (es l))
  let sign := physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) U i
  outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
    (sign * (∏ l, gauge l)⁻¹) amp C

/-- Short rows telescope the fast lines and keep the residual cofactor
grouped. The exterior assignment and its physical factors are retained
in every marked summand. -/
@[expose] noncomputable def physicalFieldRegularShortTreeRow (u : a.Lifts hT) : a.Change → ℂ :=
  let i := a.outer
  let slots := firstTreeInputSlotLabel (physicalTorusOuterWords i.1)
  let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords i.1))
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
    (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)
  let x := a.referenceSlot hT
  let image b w (γ : rgPeriodLattice T.basis) :=
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w)) (torusFirstStep_periodModeEquiv T γ)
  let amp v := sourceDirectionalDerivative
    (sourceAllocatedDirections a.1 (fun l => Pi.single (word l) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) (i.1 v)) 0
  let sign := physicalTorusFieldOrderSign (m+1) (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) U i
  vacuumShortLiftChanges i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
    sign amp C image u.val.1

/-- Signed regular field rows at one cutoff. Each of the two long
sectors uses its own complete contraction. -/
@[expose] noncomputable def physicalFieldRegularSplitRow : a.SplitIndex hT → ℂ :=
  Sum.elim (fun i => physicalFieldRegularShortTreeRow D β ξ hT G cut S O r j U a (a.shortestLift hT) i.2)
    (Sum.elim (fun _ => physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r j U a)
      (fun u => -physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U a u.val))

end

end TiltedIsing.Impl.RG.Packet3

