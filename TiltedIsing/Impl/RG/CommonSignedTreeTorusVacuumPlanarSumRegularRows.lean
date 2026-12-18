-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularCumulantMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarCutoffRow
import Mathlib.Tactic

/-! # Transfer the absolute bound to the regular paired-slot evaluator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem outerBBFProduct_eq_scaledCoordinate
    {V : Type*} [Fintype V] [LinearOrder V] {q d t n : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+t)) (G : Matrix (Fin q) (Fin q) ℂ)
    (ext : Fin t → GeneratorSpace d) (U : Finset (Fin (2*d)))
    (T : Finset (ForestPair V)) (h : ContractionHistory q T.toList.length)
    (out : Fin t → Fin (2*d)) (l r : ℂ) (amp : Fin n → ℂ) :
    outerBBFProduct T a.blackVertex a.whiteVertex h
      (l * r * a.wickSign * (contractionHistorySign h : ℂ) * (∏ j, ext j (out j)) *
        (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (out j) 1))) amp G =
      (l * r * (∏ v, amp v)) * torusFirstStepBBFCoordinateSummand a G ext U T h out := by
  unfold outerBBFProduct torusFirstStepBBFCoordinateSummand outerResidualIntegral
  ring

/-- Express the regular row in the standard coordinate summand after
choosing its physical positions. The sign and factorials are retained. -/
theorem physicalVacuumPlanarCutoffRow_eq_coordinate_of_positions
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner)
    (u : {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e owner u = p}) (j : Fin 2) :
    let words := physicalTorusOuterWords p.val
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let c t := (label t).2 != 0
    let P := u.val.val.val.1
    ∀ x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord,
      (∀ t, (x t : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label t).1 ∧
        (x t, decide ((label t).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words t).1).support : Set HexVertex)) →
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun t v =>
      physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates (x t) - torusFirstStepModeCoordinates (x v))
    let marks := vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.val.val.2
    let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v)
      (sourceAllocatedDirections owner marks v)
    let scal := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ v, amp v)
    ∀ h : VacuumTorusTupleHistory p.val,
      physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j =
        scal * torusFirstStepBBFCoordinateEntry C a c id id (fun _ => 0) ∅ h := by
  intro words a label c P x hx C marks amp scal h
  rw [physicalVacuumPlanarCutoffRow_eq_of_positions D β ξ hT cut S O e owner p h u j x hx]
  unfold physicalVacuumOrderSign torusFirstStepBBFCoordinateEntry
  exact outerBBFProduct_eq_scaledCoordinate _ _ (fun _ => 0) ∅ _ _ _ _ _ amp

/-- At each regular tuple and allocation, the absolute mass of its
quotient-ordered cutoff histories is bounded by the already controlled
absolute mass in the original planar pair order. The relative source
image, amplitudes, cutoff and both factorials are the same. -/
theorem physicalVacuumPlanarCutoff_historyMass_le_original
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner)
    (u : {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e owner u = p}) (j : Fin 2) :
    (∑' h : VacuumTorusTupleHistory p.val,
      ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j‖) ≤
    ∑' h : VacuumBarePlanarHistory u.val.val.val.1,
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        owner u.val.val h j‖ := by
  classical
  by_cases hn : Nonempty (VacuumTorusTupleHistory p.val)
  swap
  · haveI noHistory : IsEmpty (VacuumTorusTupleHistory p.val) := not_nonempty_iff.mp hn
    rw [tsum_empty]
    exact tsum_nonneg fun _ => norm_nonneg _
  obtain ⟨i⟩ := hn
  let P := u.val.val.val.1
  let Q := p.val
  have hp := (vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u.val p).mp u.property
  let hi (v : Fin (k+1)) := (hp v).choose
  obtain ⟨choice, hchoice, E', hE, B, W, hB, hW⟩ :=
    vacuumPlanar_regularProjection_colourBlocks Q P hi (fun v => (hp v).choose_spec) i
  let words := physicalTorusOuterWords Q
  let original := vacuumBarePlanarWords P
  let a := firstTreeInputWordFamily words
  let a' := firstTreeInputWordFamily original
  let label := firstTreeInputSlotLabel words
  let lab := firstTreeInputSlotLabel original
  let c t := (label t).2 != 0
  let c' t := !(lab t).2
  let x (t : Fin (Fintype.card (FirstTreeInputSlot words))) := (lab (E' t)).1
  let f := physicalVacuumNativeLatticeRow S.family S.member O j
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun t v =>
    f (torusFirstStepModeCoordinates (x t) - torusFirstStepModeCoordinates (x v))
  let C' : Matrix (Fin (Fintype.card (FirstTreeInputSlot original))) _ ℂ := fun t v =>
    f (torusFirstStepModeCoordinates (lab t).1 - torusFirstStepModeCoordinates (lab v).1)
  let buff := firstTreeChoiceRole c i.1.val
  let buff' := firstTreeChoiceRole c' choice.val
  let g := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum buff i.1.property)
  let g' := firstTreeOccurrenceRelabel a' (firstTreeBalancedRoleEnum buff' choice.property)
  have hb : g.blackVertex = g'.blackVertex ∘ B := by
    funext t
    have he := (hE (firstTreeRoleBlackSlot buff i.1.property t)).1
    rw [hB t] at he
    exact he.symm
  have hw : g.whiteVertex = g'.whiteVertex ∘ W := by
    funext t
    have he := (hE (firstTreeRoleWhiteSlot buff i.1.property t)).1
    rw [hW t] at he
    exact he.symm
  have hc :
      C.submatrix (firstTreeRoleBlackSlot buff i.1.property) (firstTreeRoleWhiteSlot buff i.1.property) =
        (C'.submatrix (firstTreeRoleBlackSlot buff' choice.property)
          (firstTreeRoleWhiteSlot buff' choice.property)).submatrix B W := by
    funext t v
    change f (torusFirstStepModeCoordinates (lab (E' (firstTreeRoleBlackSlot buff i.1.property t))).1 -
      torusFirstStepModeCoordinates (lab (E' (firstTreeRoleWhiteSlot buff i.1.property v))).1) =
      f (torusFirstStepModeCoordinates (lab (firstTreeRoleBlackSlot buff' choice.property (B t))).1 -
        torusFirstStepModeCoordinates (lab (firstTreeRoleWhiteSlot buff' choice.property (W v))).1)
    rw [hB t,hW v]
  have hx (t : Fin (Fintype.card (FirstTreeInputSlot words))) :
      (x t : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label t).1 ∧
      (x t, decide ((label t).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words t).1).support : Set HexVertex) := by
    obtain ⟨_,hq,hcolour,hmem⟩ := hE t
    refine ⟨hq,?_⟩
    rw [← hcolour]
    exact hmem
  let marks := vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.val.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v)
    (sourceAllocatedDirections owner marks v)
  let scal := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ v, amp v)
  have hrow (h : VacuumTorusTupleHistory Q) :
      physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j =
        scal * torusFirstStepBBFCoordinateEntry C a c id id (fun _ => 0) ∅ h :=
    physicalVacuumPlanarCutoffRow_eq_coordinate_of_positions D β ξ hT cut S O e owner p u j x hx h
  have hbare (h : VacuumBarePlanarHistory P) :
      physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        owner u.val.val h j =
        scal * torusFirstStepBBFCoordinateEntry C' a' c' id id (fun _ => 0) ∅ h := rfl
  simp_rw [hrow,hbare,norm_mul,tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact vacuumPlanar_bbfCoordinateMass_le_of_colourBlocks a a' c c' C C' i choice hchoice B W hb hw hc

end TiltedIsing.Impl.RG.Packet3

