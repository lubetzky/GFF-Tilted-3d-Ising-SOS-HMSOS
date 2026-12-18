-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionQuartetMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleLength

/-! # Lengths on the original native unary parent -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E
local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T

/-- The displacement seen by each original signed outgoing patch line.
The selected fast tree edges instead use their shortest representatives. -/
@[expose] noncomputable def uvNativeQuartetOutgoingLength
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    {G : CoefficientRgSampledPhysicalGrid T} {F : UVQuotientCutoff T E} {k : ↥F.orders}
    (root : HexCoord) (h : UVNativeWordHistory F k 4) (a : UVTaggedPhysicalQuartetAddress G
      (Prod.snd ∘ uvEmittingLabel h.val ∘ (finCongr h.property.2.2).symm)) : ℝ :=
  let lift := physicalT3UVMatchedSiteLift T root
  let p := uvEmittingLabel h.val ∘ (finCongr h.property.2.2).symm
  ∑ i : Fin 4,
    let x := lift (rgBerezinCoordinateIndex T (p i).1)
    let y := lift (G.sites (a.1 i).val.1).1
    let diff := if (p i).2 = 0 then y - x else x - y
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates diff + (a.1 i).val.2.val)

/-- The registered internal connecting tree of an ordinary primitive
is present on the regular size domain. The empty-source free-edge
primitive is a single edge and has the length of its canonical lift. -/
@[expose] noncomputable def uvNativeUnaryPrimitiveLength
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)} :
    TorusFirstTreesInput T J → Option ℝ
  | .inl P =>
    if h : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ) then
      some (vacuumInputConnectingLength (.inl (D.planarLift T hT P h)))
    else none
  | .inr e =>
    some (momentumNorm (rgIntegerDisplacement (lozengeNeighbor (blackVertex 0) e.val.2).1))

/-- An exceptional native row has at least one owner outside the
registered size domain. A regular row keeps its own internal, selected
and outgoing lengths, even if there is no retained plane counterpart. -/
@[expose] noncomputable def uvNativeUnaryLength
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge}
    {G : CoefficientRgSampledPhysicalGrid T} {F : UVQuotientCutoff T E} {k : ↥F.orders}
    (root : HexCoord) (h : UVNativeWordHistory F k 4) (a : UVTaggedPhysicalQuartetAddress G
      (Prod.snd ∘ uvEmittingLabel h.val ∘ (finCongr h.property.2.2).symm)) : Option ℝ :=
  let L (i : Fin (k.val+1)) := uvNativeUnaryPrimitiveLength D hT (J := J[T,E]) (h.val.1 i)
  let tree : UVNativeTupleHistory (T := T) (J := J[T,E]) (k := k.val) h.val.1 :=
    ⟨h.val.2.1, h.val.2.2.1, h.val.2.2.2.1⟩
  if ∀ i, (L i).isSome then
    some ((∑ i, (L i).getD 0) + UVNativeTupleHistory.selectedLength (P := h.val.1) tree +
      uvNativeQuartetOutgoingLength (G := G) root h a)
  else none

/-- A finite native window partitions into regular short, regular long
and exceptional rows at its own length. Equality at the threshold
belongs to the long rows. -/
theorem uvNativeUnary_sum_eq_short_add_long_add_exceptional
    {A : Type*} (F : Finset A) (length : A → Option ℝ) (R : ℝ) (row : A → ℂ) :
    (∑ a ∈ F, row a) =
      (∑ a ∈ F.filter (fun a => ∃ L, length a = some L ∧ L < R), row a) +
      (∑ a ∈ F.filter (fun a => ∃ L, length a = some L ∧ R ≤ L), row a) +
      ∑ a ∈ F.filter (fun a => length a = none), row a := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases length a with
  | none => simp
  | some L =>
    by_cases hL : L < R <;> simp [hL, le_of_not_gt, not_le.mpr]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
