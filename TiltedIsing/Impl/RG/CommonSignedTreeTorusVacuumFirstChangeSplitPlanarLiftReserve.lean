-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumEndpointFibre
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumLineMass
import Mathlib.Tactic

/-! # The spatial reserve of a complete planar lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

private theorem spatialWeight_eq_selected_exp (x : HexCoord) {s c d : ℝ}
    (hs : 0 ≤ s) (hd : momentumNorm (x.1,x.2) = d) :
    firstIntegrationSpatialWeight (c * Real.sqrt s) x = Real.exp (c * Real.sqrt (s*d)) := by
  dsimp only [firstIntegrationSpatialWeight]
  rw [Real.sqrt_mul hs, ← mul_assoc, hd]

private theorem sqrt_internalLength_le_twiceSize (P : TorusFirstTreesPlanarInput)
    {s : ℝ} (hs₁ : s ≤ 1) :
    Real.sqrt (s * vacuumInputConnectingLength P) ≤ 2 * (P.edges.card : ℝ) := by
  let n := P.edges.card
  have hn : (n : ℝ) ≤ (n : ℝ)^2 := by
    cases n with
    | zero => simp
    | succ n =>
      have h : (1 : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ n.succ)
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 1 * vacuumInputConnectingLength P :=
      mul_le_mul_of_nonneg_right hs₁ (vacuumInputConnectingLength_nonneg _)
    _ ≤ 2 * (n : ℝ) := by simpa only [one_mul] using vacuumInputConnectingLength_le_size P
    _ ≤ (2 * (n : ℝ))^2 := by nlinarith

section
variable {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
  (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
  (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT)

/-- The position in the whole planar lift of an occurrence of the torus word. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.liftedPosition
    (t : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1)))) : HexCoord :=
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  vacuumRegularReferenceSlot a R t +
    (u.val.1 (firstTreeInputSlotEnum (physicalTorusOuterWords a.outer.1) t).1).val

/-- On the actual planar fibre, the lifted slot has the prescribed quotient
coordinate and belongs to its translated endpoint. -/
theorem VacuumRegularAllocatedHistory.liftedPosition_spec :
    let word := physicalTorusOuterWords a.outer.1
    let P := (VacuumRegularAllocatedHistory.planarLiftEquiv D hT a u).val.val.val.1
    ∀ t : Fin (Fintype.card (FirstTreeInputSlot word)),
      (a.liftedPosition hT u t : HexCoord ⧸ rgPeriodLattice T.basis) =
        rgBerezinCoordinateIndex T (firstTreeInputSlotLabel word t).1 ∧
      (a.liftedPosition hT u t, decide ((firstTreeInputSlotLabel word t).2 = 0)) ∈
        ((P (firstTreeInputSlotEnum word t).1).support : Set HexVertex) := by
  intro word P t
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  have hp := congrArg Prod.fst (vacuumRegularPlanarTupleFibreEquiv_apply D T hT e a.1 a.2.1
    R.endpoint R.embedded R.projects R.small R.source R.incident R.aligned u)
  change P = _ at hp
  rw [hp]
  exact ((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
    a.outer R.endpoint R.embedded R.projects).choose_spec u.val.1).1 t

/-- The planar line length in the split is the physical displacement of the
two selected slots of the original contraction in reflected mode coordinates. -/
theorem VacuumRegularAllocatedHistory.selectedLength_liftedPosition_eq (l : a.Line) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let h := i.2.2.2.1.val
    let b := firstTreeRoleBlackSlot role i.2.1.property (jetKernelOneStepHistoryBlackEmbedding h l)
    let w := firstTreeRoleWhiteSlot role i.2.1.property (jetKernelOneStepHistoryWhiteEmbedding h l)
    let z := torusFirstStepModeCoordinates (a.liftedPosition hT u b) -
      torusFirstStepModeCoordinates (a.liftedPosition hT u w)
    a.selectedLength hT u l = momentumNorm (z.1,z.2) := by
  intro i word slots role h b w z
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let bl := f.blackVertex ∘ jetKernelOneStepHistoryBlackEmbedding h
  let wh := f.whiteVertex ∘ jetKernelOneStepHistoryWhiteEmbedding h
  have hc : ContractionHistoryCompatible i.2.2.1.val.toList f.blackVertex f.whiteVertex h :=
    (Finset.mem_filter.mp i.2.2.2.1.property).2
  have hends (l : a.Line) : s(bl l, wh l) =
      s((i.2.2.1.val.toList.get l).1.1, (i.2.2.1.val.toList.get l).1.2) :=
    contractionHistoryCompatible_get _ _ _ _ hc l
  have hs : a.lineLiftEquiv hT u l = u.val.1 (bl l) - u.val.1 (wh l) :=
    vacuumSourceLifts_equiv_apply (Γ := rgPeriodLattice T.basis) i.2.2.1.val i.2.2.1.property
      bl wh hends a.1 (fun l => ⟨(R.source l).1 - (e l).val.1, (R.aligned l).2⟩) u l
  have hd :
      (a.lineSites hT l).1 - (a.lineSites hT l).2 + ((a.lineLiftEquiv hT u) l).val =
        a.liftedPosition hT u b - a.liftedPosition hT u w := by
    rw [hs]
    let x := vacuumRegularReferenceSlot a R
    change x b - x w + ((u.val.1 (bl l)).val - (u.val.1 (wh l)).val) =
      (x b + (u.val.1 (bl l)).val) - (x w + (u.val.1 (wh l)).val)
    abel
  rw [VacuumRegularAllocatedHistory.selectedLength, hd]
  unfold momentumNorm
  congr 1
  simp only [z, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
  ring

/-- The reindexed planar tuple retains every endpoint size. -/
theorem VacuumRegularAllocatedHistory.planarLift_size_eq (v : Fin (k+1)) :
    let P := (VacuumRegularAllocatedHistory.planarLiftEquiv D hT a u).val.val.val.1
    (P v).edges.card = ((vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint v).edges.card := by
  intro P
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  have hp := congrArg Prod.fst (vacuumRegularPlanarTupleFibreEquiv_apply D T hT e a.1 a.2.1
    R.endpoint R.embedded R.projects R.small R.source R.incident R.aligned u)
  change P = _ at hp
  rw [hp, translatedInput_edges]
  exact Finset.card_image_of_injective _ (fun x y h =>
    Prod.ext (translateHex_injective _ (congrArg Prod.fst h))
      (translateHex_injective _ (congrArg Prod.snd h)))

/-- Pay for the internal trees with an endpoint size reserve and keep the
spatial selected-line product on the same planar contraction history. -/
theorem VacuumRegularAllocatedHistory.treeReserve_exp_le_planarLineWeight
    {s c : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hc : 0 ≤ c) :
    let i := a.outer
    let words := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel words
    let P := (VacuumRegularAllocatedHistory.planarLiftEquiv D hT a u).val.val.val.1
    let w x y := firstIntegrationSpatialWeight (c * Real.sqrt s)
      (torusFirstStepModeCoordinates (a.liftedPosition hT u x) -
        torusFirstStepModeCoordinates (a.liftedPosition hT u y))
    Real.exp (c * a.treeReserve hT u s) ≤
      (∏ v, Real.exp (2*c * (P v).edges.card)) *
        vacuumCoordinateLineWeight (firstTreeInputWordFamily words) (fun l => (label l).2 != 0) w i.2 := by
  intro i words label P w
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  have hline : vacuumCoordinateLineWeight (firstTreeInputWordFamily words)
      (fun l => (label l).2 != 0) w i.2 =
      ∏ l : a.Line, Real.exp (c * Real.sqrt (s * a.selectedLength hT u l)) := by
    unfold vacuumCoordinateLineWeight
    apply Finset.prod_congr rfl
    intro l _
    exact spatialWeight_eq_selected_exp _ hs (a.selectedLength_liftedPosition_eq hT u l).symm
  rw [hline, VacuumRegularAllocatedHistory.treeReserve, mul_add, Real.exp_add]
  simp only [Finset.mul_sum, Real.exp_sum]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro v _
  rw [a.planarLift_size_eq hT u v]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left (sqrt_internalLength_le_twiceSize (R.endpoint v) hs₁) hc).trans_eq
    (by ring)

end

end TiltedIsing.Impl.RG.Packet3

