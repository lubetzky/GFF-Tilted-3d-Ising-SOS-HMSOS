-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleTreeLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumCutoffOrder
import Mathlib.Tactic

/-! # Independent planar vacuum contractions on the complete regular tuple carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The Wick sign and both factorials shared by the lifted and quotient
evaluations. The outgoing assignment has empty vacuum degree. -/
@[expose] noncomputable def physicalVacuumOrderSign
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    {k : ℕ} (m : ℕ) (i : PhysicalTorusOuterHistory J k 0) : ℂ :=
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let h := i.2.2.2.1.val
  let out := i.2.2.2.2
  let L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace 0 := 0
  let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role i.2.1.property
  (m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign h : ℂ) *
    (∏ j, ext j (out j)) *
    (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (out j) 1))

/-- The original allocated cutoff row is a signed BBF product on the
submatrix of the original paired slots. This is the normalization used by
the common-lift comparison. -/
theorem physicalVacuumAllocatedCutoffRow_eq_outerBBFProduct
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E)
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k 0)
    (owner : Fin m → Fin k) :
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role i.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role i.2.1.property
    let amp v (X : CoefficientRgFiniteSource E) := physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E X) (i.1 v)
    let allocated v := sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun j => Pi.single (e j) 1) v) (amp v) 0
    physicalVacuumAllocatedCutoffRow D β ξ hT cut y C e i owner =
      outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
        (physicalVacuumOrderSign m i) allocated (C.submatrix b w) := by
  intro word label role f b w amp allocated
  unfold physicalVacuumAllocatedCutoffRow torusFirstStepBBFCoordinateEntry
  unfold torusFirstStepBBFCoordinateSummand physicalVacuumOrderSign outerBBFProduct outerResidualIntegral
  simp only [b,w,f,role,label,word,allocated,amp,Function.comp_def]
  ring

/-- The unphased planar vacuum contraction uses the actual bare planar
endpoints in their source-rooted projection fibre. No finite-volume
vacuum, covariance difference or corrected scalar enters its definition.
The slot lift is uniquely determined inside each embedded endpoint. -/
noncomputable def physicalVacuumPlanarCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner) (h : VacuumTorusTupleHistory p.val)
    (u : {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e owner u = p})
    (j : Fin 2) : ℂ := by
  let i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0 :=
    ⟨p.val,h⟩
  let P := u.val.val.val.1
  have hp := (vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u.val p).mp u.property
  let hi (v : Fin (k+1)) := (hp v).choose
  let x := (physicalVacuumHistory_exists_translatableSlotLift y i P hi
    (fun v => (hp v).choose_spec)).choose
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let b := firstTreeRoleBlackSlot role i.2.1.property
  let w := firstTreeRoleWhiteSlot role i.2.1.property
  let marks := vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.val.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v)
    (sourceAllocatedDirections owner marks v)
  let pos := torusFirstStepModeCoordinates ∘ x
  let C : Matrix _ _ ℂ :=
    fun a d => physicalVacuumNativeLatticeRow S.family S.member O j (pos (b a) - pos (w d))
  exact outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
    (physicalVacuumOrderSign (m+1) i) amp C

/-- The planar contraction is independent of how its full slot lift was
obtained. A representative in each embedded endpoint with the required
quotient coordinate gives the same signed row. -/
theorem physicalVacuumPlanarCutoffRow_eq_of_positions
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner) (h : VacuumTorusTupleHistory p.val)
    (u : {u : {u : VacuumPlanarTuple T (Subtype.val ∘ e) owner // VacuumPlanarTupleRegular D u} //
      vacuumRegularPlanarTupleProject D T hT e owner u = p})
    (j : Fin 2) :
    let i : PhysicalTorusOuterHistory _ (k+1) 0 := ⟨p.val,h⟩
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let slot := firstTreeInputSlotEnum word
    let P := u.val.val.val.1
    ∀ x : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord,
      (∀ l, (x l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x l, decide ((label l).2 = 0)) ∈ ((P (slot l).1).support : Set HexVertex)) →
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let b := firstTreeRoleBlackSlot role i.2.1.property
    let w := firstTreeRoleWhiteSlot role i.2.1.property
    let marks := vacuumLiftedSourceEdge T (Subtype.val ∘ e) u.val.val.val.2
    let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v)
      (sourceAllocatedDirections owner marks v)
    let R := torusFirstStepModeCoordinates
    let g : Matrix _ _ ℂ := fun a d =>
      physicalVacuumNativeLatticeRow S.family S.member O j (R (x (b a)) - R (x (w d)))
    physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j =
      outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
        (physicalVacuumOrderSign (m+1) i) amp g := by
  intro i word label slot P x hx role f b w marks amp R g
  have hp := (vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u.val p).mp u.property
  let hi (v : Fin (k+1)) := (hp v).choose
  let X := physicalVacuumHistory_exists_translatableSlotLift y i P hi (fun v => (hp v).choose_spec)
  let x₀ := X.choose
  have h₀ (l : Fin (Fintype.card (FirstTreeInputSlot word))) :
      (x₀ l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label l).1 ∧
      (x₀ l, decide ((label l).2 = 0)) ∈ ((P (slot l).1).support : Set HexVertex) := by
    have ht (v : Fin (k+1)) : (lastModeUVTranslateInput 0 (P v)).support = (P v).support := by
      rw [lastModeUVTranslateInput_support]
      have hz : translateHex (0 : HexCoord) = id := by funext z; simp [translateHex]
      rw [hz, Finset.image_id]
    simpa only [x₀, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero, ht] using (X.choose_spec 0).1 l
  have he : x₀ = x := by
    funext l
    apply congrArg Prod.fst
      (hi (slot l).1 (h₀ l).2 (hx l).2 (Prod.ext ((h₀ l).1.trans (hx l).1.symm) rfl))
  let eval (z : Fin (Fintype.card (FirstTreeInputSlot word)) → HexCoord) :=
    outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
      (physicalVacuumOrderSign (m+1) i) amp (fun a d =>
        physicalVacuumNativeLatticeRow S.family S.member O j (R (z (b a)) - R (z (w d))))
  change eval x₀ = eval x
  exact congrArg eval he

end TiltedIsing.Impl.RG.Packet3

