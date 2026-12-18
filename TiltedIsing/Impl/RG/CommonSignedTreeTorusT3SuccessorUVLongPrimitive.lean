-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongImageWindow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortLiftWindow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumSlotGeometry
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine

/-! # The retained primitive in the unary UV length test -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The registered planar lift of the interaction pattern occurring in
the sole UV input. Its support supplies the internal length, and the
same lift projects every original Wick slot, including the residual ones. -/
theorem uvRegularUnaryPrimitive_slots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {J : Finset (RGTorusEdgeOrbit T)} {n : ℕ}
    (h : PhysicalTorusOuterHistory J 1 n) (q : TorusFirstTreesSmallPattern D T)
    (hq : h.1 0 = .inl q.val)
    (hs : (rgTorusPatternSize q.val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let P := D.planarLift T hT q.val q.property
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    ∃ o : Q[T] → HexCoord, (∀ z, (o z : Q[T]) = z) ∧
      ∀ j, (o (rgBerezinCoordinateIndex T (label j).1), decide ((label j).2 = 0)) ∈
        rgPlanarPatternSupportFinset P := by
  intro P word label
  have hsize : rgPlanarPatternSize P = rgTorusPatternSize q.val :=
    (D.planarLift_size T hT q.val q.property).symm
  obtain ⟨o, ho, hfix⟩ := physicalT3_uvShortPlanarInput_exists_section D hT P (hsize ▸ hs)
  let A : Fin 1 → TorusFirstTreesPlanarInput := fun _ => .inl P
  have hi (v : Fin 1) :
      Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((A v).support : Set HexVertex) :=
    torusFirstTrees_canonicalLift_injective D T hT q
  have hp (v : Fin 1) : (h.1 v).map id Subtype.val = (A v).project T (hi v) := by
    rw [Subsingleton.elim v 0, hq]
    exact congrArg Sum.inl (torusFirstTrees_project_canonicalLift D T hT q).symm
  obtain ⟨x, hx⟩ := physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1) h A hi hp
  have hzero (v : Fin 1) : (lastModeUVTranslateInput 0 (A v)).support = (A v).support := by
    rw [lastModeUVTranslateInput_support]
    have hz : translateHex (0 : HexCoord) = id := by funext z; simp [translateHex]
    rw [hz, Finset.image_id]
  refine ⟨o, ho, fun j => ?_⟩
  have hj := (hx 0).1 j
  have hproj : (x j : Q[T]) = rgBerezinCoordinateIndex T (label j).1 := by
    simpa only [Pi.zero_apply, AddSubgroup.coe_zero, add_zero] using hj.1
  have hmem : (x j, decide ((label j).2 = 0)) ∈ rgPlanarPatternSupportFinset P := by
    have hm : (x j, decide ((label j).2 = 0)) ∈
        ((lastModeUVTranslateInput 0 (A (firstTreeInputSlotEnum word j).1)).support :
          Set HexVertex) := by
      simpa only [Pi.zero_apply, AddSubgroup.coe_zero, add_zero] using hj.2
    rw [hzero (firstTreeInputSlotEnum word j).1] at hm
    exact hm
  rw [← hproj, hfix _ hmem]
  exact hmem

/-- A root slot in the registered lift projects into the very input
support used in the native pressure budget. -/
theorem uvRegularUnaryPrimitive_mem_inputSupport
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    (q : TorusFirstTreesSmallPattern D T) (hq : p = .inl q.val)
    (u : HexVertex)
    (hu : u ∈ rgPlanarPatternSupportFinset (D.planarLift T hT q.val q.property)) :
    quotientHex (rgPeriodLattice T.basis) u ∈ torusFirstTreesInputSupport p := by
  let P := D.planarLift T hT q.val q.property
  have hi := torusFirstTrees_canonicalLift_injective D T hT q
  rw [hq]
  change _ ∈ rgTorusPatternSupport q.val
  rw [← torusFirstTrees_project_canonicalLift D T hT q,
    torusFirstStep_projectedPattern_support_eq T P hi]
  exact Finset.mem_image_of_mem _ hu

/-- Each edge of the registered lift accounts for exactly two Wick
slots of the retained torus word. -/
theorem uvRegularUnaryPrimitive_card_slots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    (q : TorusFirstTreesSmallPattern D T) (hq : p = .inl q.val) :
    let P : TorusFirstTreesPlanarInput := .inl (D.planarLift T hT q.val q.property)
    Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords (fun _ : Fin 1 => p))) =
      2 * P.edges.card := by
  intro P
  rw [hq]
  change Fintype.card (Σ _ : Fin 1, Fin (torusFirstTreesPatternWord q.val).length) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_one]
  have hlen (L : List (RGTorusEdgeOrbit T)) :
      (L.flatMap torusFirstTreesPatternEdgeWord).length = 2 * L.length := by
    induction L with
    | nil => simp
    | cons e L ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [torusFirstTreesPatternEdgeWord, List.length_cons, List.length_nil]
      omega
  rw [torusFirstTreesPatternWord, hlen, Finset.length_toList]
  have hsize := D.planarLift_size T hT q.val q.property
  change _ = 2 * (rgPlanarPatternEdges (D.planarLift T hT q.val q.property)).card
  rw [rgPlanarPatternEdges_card]
  exact congrArg (2 * ·) hsize

/-- Split the finite emission at the internal length of the registered
lift of the very input retained by the native history. The original
section and image window still evaluate the signed emission. -/
theorem uvJointEmission_regularUnary_eq_short_add_long
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} (h : PhysicalTorusOuterHistory J[T,E] 1 G.modes)
    (q : {q : TorusFirstTreesSmallPattern D T // h.1 0 = .inl q.val})
    {images : Fin (2 * d) → Finset Γ[T]}
    (W : Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images))
    (X : CoefficientRgFiniteSource E) :
    let P : TorusFirstTreesPlanarInput := .inl (D.planarLift T hT q.val.val q.val.property)
    let L u := vacuumInputConnectingLength P +
      ∑ i, firstIntegrationLatticeLength (uvJointOutgoingDisplacement out o (uvEmittingLabel h) u i)
    uvJointEmission D β ξ hT cut G S O r out o C h W X =
      uvJointEmission D β ξ hT cut G S O r out o C h
        (W.filter (fun u => L u < vacuumTreeSystole T / 4)) X +
      uvJointEmission D β ξ hT cut G S O r out o C h
        (W.filter (fun u => vacuumTreeSystole T / 4 ≤ L u)) X :=
  uvJointEmission_eq_short_add_long D β ξ hT cut G S O r out o C h _ W X

/-- On the same regular native address, a long shortest-length test
implies that its retained image tuple is long. This implication keeps
the original history and image assignment, even at the cutoff. -/
theorem uvRegularUnary_imageLong_of_shortestLong
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {J : Finset (RGTorusEdgeOrbit T)} {d n : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord) (h : PhysicalTorusOuterHistory J 1 n)
    (q : {q : TorusFirstTreesSmallPattern D T // h.1 0 = .inl q.val})
    {images : Fin (2 * d) → Finset Γ[T]}
    (u : Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images) :
    let P : TorusFirstTreesPlanarInput := .inl (D.planarLift T hT q.val.val q.val.property)
    let x i := uvJointOutgoingDisplacement out o (uvEmittingLabel h) u i
    let y i := x i + (vacuumTreeShortestShift Γ[T] (x i)).val
    vacuumTreeSystole T / 4 ≤ vacuumInputConnectingLength P +
        ∑ i, firstIntegrationLatticeLength (y i) →
      vacuumTreeSystole T / 4 ≤ vacuumInputConnectingLength P +
        ∑ i, firstIntegrationLatticeLength (x i) := by
  intro P x y hlong
  exact hlong.trans (uvJointOutgoing_shortestLength_le_imageLength out o (uvEmittingLabel h) P u)

/-- One lifted outgoing displacement contributes to the positive
periodized profile at the pinned quotient root. This uses the original
difference fibre, with no count of its quotient representatives. -/
theorem uvPinnedProfile_le_periodizedSupportLine
    (T : RGTorusShape) (g : Pt → ℝ) (hg : Summable g) (hg₀ : ∀ z, 0 ≤ g z)
    (pin x : HexVertex) :
    ENNReal.ofReal ‖g (torusFirstStepModeCoordinates (x.1 - pin.1))‖ ≤
      vacuumShortSupportLine T g (quotientHex (rgPeriodLattice T.basis) pin)
        (quotientHex (rgPeriodLattice T.basis) x) := by
  rw [Real.norm_of_nonneg (hg₀ _), map_sub]
  apply ENNReal.ofReal_le_ofReal
  let q := quotientHex (rgPeriodLattice T.basis) pin
  let v := quotientHex (rgPeriodLattice T.basis) x
  have hq := vacuumShortQuotientLine_eq_of_positions T g v.1 q.1 x.1 pin.1 rfl rfl
  let d := torusFirstStepModeCoordinates x.1 - torusFirstStepModeCoordinates pin.1
  have hsum : Summable fun γ : Γ[T] => g (d + γ.val) :=
    hg.comp_injective (fun _ _ h => Subtype.ext (add_left_cancel h))
  have hLine : g d ≤ vacuumShortQuotientLine T g v.1 q.1 := by
    rw [hq]
    simpa only [vacuumShortLineMajorant, d, AddSubgroup.coe_zero, add_zero] using hsum.le_tsum 0 (fun _ _ => hg₀ _)
  exact hLine.trans (le_add_of_nonneg_left (tsum_nonneg (fun _ => hg₀ _)))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
