-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalResidualCases
import TiltedIsing.Impl.RG.FirstTreesPatchWords
import TiltedIsing.Impl.RG.FirstTreesRoleSupport
import Mathlib.Tactic

/-! # Canonical balanced choices in the signed ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers MeasureTheory
open scoped BigOperators Classical

/-- Apply the signed ultraviolet estimate to the actual balanced BBF
choice of a canonical projected tuple. The covariance labels are injective
on the black slots, and the row and column owners are those of the
canonical occurrence relabeling (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalChoice_signedCoordinate_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a cD : ℝ, 0 < a → a ≤ a₀ → 0 ≤ cD →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex)),
      (∀ i, (rgPlanarPatternSize (p i).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * (a + cD) ≤ C₁.rowExponent →
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    ∀ (P : Finset (Fin (Fintype.card (FirstTreeInputSlot words)))),
    let role := firstTreeChoiceRole colour P
    ∀ (hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack),
    let q := firstTreeRoleCount role .fastBlack
    let e := firstTreeRoleCount role .external
    let bslot := firstTreeRoleBlackSlot role hbal
    let wslot := firstTreeRoleWhiteSlot role hbal
    let rows i := (label (bslot i)).1
    let columns j := (label (wslot j)).1
    let l := label ∘ firstTreeRoleExternalSlot role hbal
    let occ := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role hbal)
    ∀ (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length)
      (_ : ContractionHistoryCompatible S.toList occ.blackVertex occ.whiteVertex h),
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (Z : Fin (m + 1) → rgPeriodLattice T.basis)
        (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          ((patch (columns j).1).black l + (Z (columns j).1).val)
          ((patch (rows i).1).white (rows i).2 + (Z (rows i).1).val) γ
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    ∀ {d : ℕ}
      (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
      (_ : Function.Injective out),
    ∀ (rB rW : ℝ), 0 ≤ rB → 0 ≤ rW →
      Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
        ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖) →
      let Γ := rgPeriodLattice T.basis
      let R : Fin (q - S.toList.length) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
      let B (j : Fin (q - S.toList.length)) :=
        if (patch (columns (contractionResidualWhite h j)).1).IsWhiteInterior (columns (contractionResidualWhite h j)).2 then 1
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      let rowMass (i : Fin S.toList.length) :=
        ∑' γ : torusFirstStepModePeriodLattice T,
          let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
            torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
          firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
      let legMass (i : Fin e) := Real.exp (2 * cD) *
        (if (l i).2 then
          firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rW
        else firstNodeBlackExternalCost (patch (l i).1.1) cut.cutoff.weights cut.profile.toFun
          cut.cutoff.d.1 (2 * cD) rB (l i).1.2)
      let b v j := (patch v).black j
      let w v j := (patch v).white j
      let cB := rB / Real.sqrt cut.cutoff.d.1
      let cW := rW * Real.sqrt cut.cutoff.d.1
      let planarDet X := ∫ s in cube, (wickResidualMatrix S occ.blackVertex occ.whiteVertex X s h).det
      let Q := HexCoord ⧸ Γ
      let support := {U : Finset (Fin (2 * d)) // U.card = e}
      let enum (U : support) : Fin e ≃ U.val :=
        (finCongr ((Fintype.card_coe U.val).trans U.property).symm).trans (Fintype.equivFin U.val).symm
      let v (U : support) (i : Fin e) := (enum U i).val
      ∀ (pin : Fin e),
      let Γm := torusFirstStepModePeriodLattice T
      let coord (p : Q) := -torusFirstStepModeQuotientEquiv T p
      let W (U : Finset (Fin (2 * d))) :=
        Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γm (coord ∘ Prod.fst ∘ out) U))
      let I (j : Fin e) := (Fin (m + 1) → Γ) × {δ : Fin e → Γ // δ j = 0}
      let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
      let exterior := torusFirstTreesTransformExternal K
        (torusFirstTreesPhysicalExternalVector ST cut y cB cW out)
      let actual (U : Finset (Fin (2 * d))) :=
        ∑ label, torusFirstStepBBFCoordinateSummand occ C (exterior ∘ l) U S h label
      let principal (U : support) (p : I pin) :=
        ∑ σ : Equiv.Perm (Fin e),
          ((occ.wickSign * (contractionHistorySign h : ℂ)) *
            (monomialBasis d).coord U.val (ExteriorAlgebra.ιMulti ℂ e
              (fun i => Pi.single (v U (σ i)) 1))) *
            (contractionCovarianceProduct (entry p.1 0) h *
              ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w (l i) (out (v U (σ i))).2
                (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * planarDet (entry p.1 0)
      let reference (U : Finset (Fin (2 * d))) :=
        if hU : U.card = e then ∑' p, principal ⟨U, hU⟩ p else 0
      (∀ U, Summable (principal U)) ∧
      (∑ U, W U * ‖actual U - reference U‖) ≤
          ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
            ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))) *
          (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) * ∏ i, legMass i := by
  intro Cg
  have hbound :=
    lastMode_movingCanonicalForest_diameterWeightedSignedCoordinate_le_allResiduals_of_fastBounds F hfast
  intro a cD ha haa hcD Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent n patch words label colour P role hbal q e bslot wslot
    rows columns l occ S hS h hcompat row col ST K C entry cube c₀ η hc₀ hη d out hout
    rB rW hrB hrW hf Γ R B rowMass legMass b w cB cW planarDet Q support enum vOut pin
  have hrow (i : Fin q) : (rows i).1 = occ.blackVertex i :=
    firstTreePatchSlotLabel_owner n (bslot i)
  have hcol (j : Fin q) : (columns j).1 = occ.whiteVertex j :=
    firstTreePatchSlotLabel_owner n (wslot j)
  have hblack (i : Fin q) : colour (bslot i) = true :=
    firstTreeChoiceRole_black_colour _ _ _ (firstTreeRoleBlackSlot_role role hbal i)
  have hrows : Function.Injective rows := by
    intro i j hij
    have hlabel : label (bslot i) = label (bslot j) :=
      Prod.ext hij ((hblack i).trans (hblack j).symm)
    apply firstTreeRoleBlackSlot_injective role hbal
    apply firstTreePatchSlotPosition_injOn patch true (hblack i) (hblack j)
    exact Prod.ext ((firstTreePatchSlotLabel_owner n (bslot i)).symm.trans
      ((congrArg (fun x => x.1) hij).trans (firstTreePatchSlotLabel_owner n (bslot j))))
      (congrArg (firstTreePatchLabelPosition patch) hlabel)
  with_reducible
    exact hbound a cD ha haa hcD A hT L M p hi hsmall
      cut y hy₀ hy₁ hy₂ z hbare D a₁ hweights hkernel hExponent rows columns hrows S hS h
      c₀ η hc₀ hη l occ hrow hcol hcompat out hout rB rW hrB hrW hf pin

end TiltedIsing.Impl.Transfer
