-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalEmptyResidual
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import Mathlib.Tactic

/-! # Uniform comparison across residual block sizes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers MeasureTheory
open scoped BigOperators Classical

/-- The same positive-degree principal reference applies to every residual
block size in the regular canonical tuple. Empty blocks have zero error.
Nonempty blocks are bounded by the same completed row, Gram, and exterior
costs that enter the tree sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalForest_diameterWeightedSignedCoordinate_le_allResiduals_of_fastBounds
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
    ∀ {q : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (_ : Function.Injective rows)
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length),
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
    ∀ {e d : ℕ} (l : Fin e → FirstTreePatchLabel n)
      (occ : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + e))
      (_ : ∀ i, (rows i).1 = occ.blackVertex i) (_ : ∀ j, (columns j).1 = occ.whiteVertex j)
      (_ : ContractionHistoryCompatible S.toList occ.blackVertex occ.whiteVertex h)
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
  have hnonempty :=
    lastMode_movingCanonicalForest_diameterWeightedSignedCoordinate_le_of_matchedKernel_and_fastBounds F hfast
  intro a cD ha haa hcD Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent n patch q rows columns hrows S hS h row col ST K C entry
    cube c₀ η hc₀ hη e
  cases e with
  | zero =>
    intro d l occ hr hc hcompat out hout rB rW hrB hrW hf Γ R B rowMass legMass b w cB cW
      planarDet Q support enum vOut pin
    exact Fin.elim0 pin
  | succ e =>
    intro d l occ hr hc hcompat out hout rB rW hrB hrW hf Γ R B rowMass legMass b w cB cW
      planarDet Q support enum vOut pin Γm coord W I x exterior actual principal reference
    by_cases hz : q - S.toList.length = 0
    · have hzero := lastMode_movingCanonicalForest_signedCoordinate_eq_of_emptyResidual F T L M p hi
        cut y z rows columns S hS h hz l occ hr hc hcompat out hout cB cW pin
      have hEq (U) : actual U = reference U := hzero.2 U
      refine ⟨hzero.1, ?_⟩
      simp only [hEq, sub_self, norm_zero, mul_zero, Finset.sum_const_zero]
      have hrow : ∀ i, 0 ≤ rowMass i := fun i => tsum_nonneg fun _ =>
        mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
      have hB : ∀ j, 0 ≤ B j := by
        intro j
        unfold B
        split <;> positivity
      have hleg : ∀ i, 0 ≤ legMass i := by
        intro i
        apply mul_nonneg (Real.exp_nonneg _)
        split
        · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hrW
        · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hrB _
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity [hfast.column_pos])
        (Finset.prod_nonneg fun i _ => hrow i)) (mul_nonneg
          (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
          (Finset.prod_nonneg fun j _ => hB j))) (Finset.prod_nonneg fun i _ => hleg i)
    · have hpos : 0 < q - S.toList.length := Nat.pos_of_ne_zero hz
      let k := q - S.toList.length - 1
      have hk : k + 1 = q - S.toList.length := by dsimp [k]; omega
      obtain ⟨hs, hb⟩ := hnonempty a cD ha haa hcD A hT L M p hi hsmall
        cut y hy₀ hy₁ hy₂ z hbare D a₁ hweights hkernel hExponent rows columns hrows S hS h hk
        c₀ η hc₀ hη l occ hr hc hcompat out hout rB rW hrB hrW hf pin
      refine ⟨hs, hb.trans_eq ?_⟩
      have hGram : (∏ j : Fin (k + 1), B (finCongr hk j)) = ∏ j, B j :=
        (finCongr hk).prod_comp B
      have hRows : (∏ j : Fin (k + 1), R (finCongr hk j)) = ∏ j, R j :=
        (finCongr hk).prod_comp R
      rw [hGram, hRows]

end TiltedIsing.Impl.Transfer
