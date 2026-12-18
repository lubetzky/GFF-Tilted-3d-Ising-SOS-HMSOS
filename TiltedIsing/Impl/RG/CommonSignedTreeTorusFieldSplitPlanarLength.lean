-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareLineMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumEndpointFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitPlanarTransport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # The full length of a lifted retained-field history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The recursively deleted lines give the sum over the two selected
slot embeddings, in their original contraction order. -/
theorem vacuumPlanarContractionLength_eq_sum_slots
    {q r : ℕ} (d : Matrix (Fin q) (Fin q) ℝ) (h : ContractionHistory q r) :
    vacuumPlanarContractionLength d h =
      ∑ l : Fin r, d (jetKernelOneStepHistoryBlackEmbedding h l)
        (jetKernelOneStepHistoryWhiteEmbedding h l) := by
  apply Real.exp_injective
  apply Complex.ofReal_injective
  rw [exp_contractionLength_eq_covarianceProduct]
  let C : Matrix (Fin q) (Fin q) ℂ := fun i j => (Real.exp (d i j) : ℂ)
  change contractionCovarianceProduct C h = _
  rw [jetKernelOneStep_history_covariance_prod C h, Real.exp_sum, Complex.ofReal_prod]

namespace PhysicalFieldRegularAllocatedHistory

variable {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
  {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge}
  {k m n : ℕ} {word : Fin (m+1) → E}
  (a : PhysicalFieldRegularAllocatedHistory D T word k n) (u : a.Lifts hT)

/-- The selected line length is measured between its two lifted slots
in the reflected mode coordinates of the original planar contraction. -/
theorem selectedLength_liftedSlot_eq (l : a.Line) :
    let i := a.outer
    let W := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel W
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let h := i.2.2.2.1.val
    let b := firstTreeRoleBlackSlot role i.2.1.property (jetKernelOneStepHistoryBlackEmbedding h l)
    let w := firstTreeRoleWhiteSlot role i.2.1.property (jetKernelOneStepHistoryWhiteEmbedding h l)
    let z := torusFirstStepModeCoordinates (a.liftedSlot hT u b) -
      torusFirstStepModeCoordinates (a.liftedSlot hT u w)
    a.selectedLength hT u l = momentumNorm (z.1,z.2) := by
  classical
  intro i W slots role h b w z
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily W)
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
      bl wh hends a.1 (fun l => ⟨(R.source l).1 - (word l).val.1, (R.aligned l).2⟩) u l
  have hd :
      (a.lineSites hT l).1 - (a.lineSites hT l).2 + ((a.lineLiftEquiv hT u) l).val =
        a.liftedSlot hT u b - a.liftedSlot hT u w := by
    rw [hs]
    let x := a.referenceSlot hT
    change x b - x w + ((u.val.1 (bl l)).val - (u.val.1 (wh l)).val) =
      (x b + (u.val.1 (bl l)).val) - (x w + (u.val.1 (wh l)).val)
    abel
  rw [PhysicalFieldRegularAllocatedHistory.selectedLength, hd]
  unfold momentumNorm
  congr 1
  simp only [z, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
  ring

/-- The internal length survives the tuple reindexing with a budget
of twice the original endpoint size. -/
theorem connectingLength_le_planarSize (v : Fin (k+1)) :
    let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
    let P := (a.planarLiftEquiv hT u).val.val.val.1
    vacuumInputConnectingLength (R.endpoint v) ≤ 2 * ((P v).edges.card : ℝ) := by
  intro R P
  have hp := congrArg Prod.fst (vacuumRegularPlanarTupleFibreEquiv_apply D T hT word a.1 a.2.1
    R.endpoint R.embedded R.projects R.small R.source R.incident R.aligned u)
  change P = _ at hp
  have hcard : (P v).edges.card = (R.endpoint v).edges.card := by
    rw [hp, translatedInput_edges]
    exact Finset.card_image_of_injective _ (fun x y h =>
      Prod.ext (translateHex_injective _ (congrArg Prod.fst h))
        (translateHex_injective _ (congrArg Prod.snd h)))
  rw [hcard]
  exact vacuumInputConnectingLength_le_size _

end PhysicalFieldRegularAllocatedHistory

end TiltedIsing.Impl.RG.Packet3

