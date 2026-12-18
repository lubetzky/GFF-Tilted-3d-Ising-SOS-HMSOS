-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSelectedRow
import Mathlib.Tactic

/-! # A common selected-line majorant for the residual-image marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- For the named short residual row, sum the image of the marked
entry in absolute value while retaining the original cofactor and
the same fibre majorant on every selected line. -/
theorem physicalVacuumRegularShortTreeRow_residualMass_le_of_fibreMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (a : VacuumRegularAllocatedHistory D T (k := k+1) e)
    (u : a.Lifts hT) (hu : a.treeLength hT u < vacuumTreeSystole T / 4)
    {η : ℝ} (hη : 0 ≤ η) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role i.2.1.property)
    let bs := firstTreeRoleBlackSlot role i.2.1.property
    let ws := firstTreeRoleWhiteSlot role i.2.1.property
    let tree := i.2.2.1.val
    let hist := i.2.2.2.1.val
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    let xB b := x (bs b) + (u.val.1 (f.blackVertex b)).val
    let xW w := x (ws w) + (u.val.1 (f.whiteVertex w)).val
    let C := (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j).submatrix
      (Prod.fst ∘ slots ∘ bs) (Prod.fst ∘ slots ∘ ws)

    let q := firstTreeRoleCount role .fastBlack
    let Γ := rgPeriodLattice T.basis
    let P : Matrix (Fin q) (Fin q) ℂ := fun b w => physicalVacuumNativeSiteImage S O j (xB b) (xW w) 0
    let alloc v := sourceDirectionalDerivative
      (sourceAllocatedDirections a.1 (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)) 0
    let mass (d : HexCoord) := firstIntegrationSpatialWeight η d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖
    let M (l : a.Line) := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
        torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l)))
    Summable mass →
    ∀ (b w : Fin (q - tree.toList.length)),
      let cf := shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C P w (Pi.single b 1)
      let row (γ : {g : Γ // g ≠ 0}) := physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a u
        (.inr (.inr ((b,w),γ)))
      Summable (fun γ => ‖row γ‖) ∧
        (∑' γ, ‖row γ‖) ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (‖physicalVacuumOrderSign (m+1) i * ∏ v, alloc v‖ * (∏ l, M l) *
            ‖cf‖ * ∑' d, mass d) := by
  intro i word slots role f bs ws tree hist x xB xW C q Γ P alloc mass M hf b w cf row
  let B := vacuumTreeSystole T / 4
  let L := 3 * vacuumTreeSystole T / 4
  have hperiod (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
      B + L ≤ momentumNorm (γ.val.1,γ.val.2) := by
    let eqv := torusFirstStep_periodModeEquiv T
    let p := eqv.symm γ
    have hp : p ≠ 0 := by
      intro h
      apply hγ
      rw [← eqv.apply_symm_apply γ, ← show p = eqv.symm γ from rfl, h, map_zero]
    have hlen := (vacuumTreeSystole_spec T).2 p hp
    have he : γ.val = torusFirstStepModeCoordinates p.val :=
      (congrArg Subtype.val (eqv.apply_symm_apply γ)).symm
    rw [show B + L = vacuumTreeSystole T by dsimp [B,L]; ring, he]
    simpa [torusFirstStepModeCoordinates, momentumNorm, rgIntegerDisplacement] using hlen
  have hclose (b w : Fin q) :
      let z := torusFirstStepModeCoordinates (xB b) - torusFirstStepModeCoordinates (xW w)
      momentumNorm (z.1,z.2) ≤ B := by
    exact (a.shortLift_pair_lt hT u hu (xB b) (xW w)
      (a.liftedSlot_mem hT u (bs b)) (a.liftedSlot_mem hT u (ws w))).le
  let lifted : Matrix (Fin q) (Fin q) ℂ := fun b w =>
    physicalVacuumNativeSiteImage S O j (x (bs b)) (x (ws w))
      (torusFirstStep_periodModeEquiv T (u.val.1 (f.blackVertex b) - u.val.1 (f.whiteVertex w)))
  have hP : lifted = P := by
    ext b w
    exact physicalVacuumNativeSiteImage_eq_zero_at_lifts S O j (x (bs b)) (x (ws w)) _ _
  have hprincipal (l : a.Line) :
      ‖P (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l)‖ ≤ M l := by
    let d := torusFirstStepModeCoordinates (xB (jetKernelOneStepHistoryBlackEmbedding hist l)) -
      torusFirstStepModeCoordinates (xW (jetKernelOneStepHistoryWhiteEmbedding hist l))
    let Γ' := torusFirstStepModePeriodLattice T
    have hsum : Summable (fun γ : Γ' => mass (d+γ.val)) :=
      hf.comp_injective (fun _ _ h => Subtype.ext (add_left_cancel h))
    change ‖physicalVacuumNativeSiteImage S O j _ _ 0‖ ≤ M l
    rw [physicalVacuumNativeSiteImage_norm_eq]
    refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (hsum.le_tsum 0 fun γ _ => ?_)
    · exact Real.one_le_exp (mul_nonneg hη (Real.sqrt_nonneg _))
    · exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hlines : ‖contractionCovarianceProduct P hist‖ ≤ ∏ l, M l := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hprincipal l)
  let old (γ : {g : Γ // g ≠ 0}) :=
    physicalVacuumFirstChangeRow D β ξ hT G cut S O r e (.regular j a u (.inr (.inr ((b,w),γ))))
  have he (γ : {g : Γ // g ≠ 0}) : ‖old γ‖ = ‖row γ‖ := by
    let sign : ℂ := if j = 1 then 1 else -1
    change ‖sign * row γ‖ = _
    rw [norm_mul]
    have hs : ‖sign‖ = 1 := by unfold sign; split <;> simp
    rw [hs, one_mul]
  let amp := physicalVacuumOrderSign (m+1) i * ∏ v, alloc v
  have ho := physicalVacuumFirstChange_residualMass_of_weightedCovariance
    D β ξ hT G cut S O r e j a u hη hperiod hf b w
  have hh := hclose (contractionResidualBlack hist b) (contractionResidualWhite hist w)
  dsimp only at hh
  change Summable (fun γ => ‖old γ‖) ∧
    (∑' γ, ‖old γ‖) ≤
      (‖amp * contractionCovarianceProduct lifted hist‖ *
        ‖shellResidualMarkedColumn tree f.blackVertex f.whiteVertex hist C lifted w (Pi.single b 1)‖) *
      ((if momentumNorm ((torusFirstStepModeCoordinates (xB (contractionResidualBlack hist b)) -
          torusFirstStepModeCoordinates (xW (contractionResidualWhite hist w))).1,
          (torusFirstStepModeCoordinates (xB (contractionResidualBlack hist b)) -
          torusFirstStepModeCoordinates (xW (contractionResidualWhite hist w))).2) ≤ B
        then Real.exp (-η * Real.sqrt L) else 1) * ∑' d, mass d) at ho
  rw [hP, ite_eq_left hh, norm_mul] at ho
  refine ⟨ho.1.congr he,?_⟩
  simp_rw [← he]
  refine ho.2.trans ?_
  have hδ : 0 ≤ Real.exp (-η * Real.sqrt L) * ∑' d, mass d :=
    mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun t => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ‖amp‖ * (∏ l, M l) * ‖cf‖ * (Real.exp (-η * Real.sqrt L) * ∑' d, mass d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlines (norm_nonneg _)) (norm_nonneg _)) hδ
    _ = _ := by dsimp only [L,amp]; ring

end TiltedIsing.Impl.RG.Packet3

