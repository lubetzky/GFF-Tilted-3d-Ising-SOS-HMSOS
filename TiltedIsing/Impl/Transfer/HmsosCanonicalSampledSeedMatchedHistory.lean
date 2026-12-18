-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedRegularHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalResidualCases
import Mathlib.Tactic

/-! # Signed source comparison on the canonical selected history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Combine the two numerical estimates for one physical positive-degree
BBF history. One source occurrence pins the input translation, while the
first retained output fixes the relative output chart. Both torus and
planar coordinates carry the same signed BBF factor. The source
increment is evaluated at each absolute planar lift, including the
free-edge source, and the signed sum includes only embedded inputs
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVMatchedHistory_regularMass_le_of_fastBounds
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
      (hrows : Function.Injective rows)
      (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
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
    ∀ {k d : ℕ} (l : Fin (k + 2) → FirstTreePatchLabel n)
      (occ : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + (k + 2)))
      (hr : ∀ i, (rows i).1 = occ.blackVertex i) (hc : ∀ j, (columns j).1 = occ.whiteVertex j)
      (hcompat : ContractionHistoryCompatible S.toList occ.blackVertex occ.whiteVertex h)
      (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
      (hout : Function.Injective out),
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
      let legMass (i : Fin (k + 2)) := Real.exp (2 * cD) *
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
      let support := {U : Finset (Fin (2 * d)) // U.card = k + 2}
      let enum (U : support) : Fin (k + 2) ≃ U.val :=
        (finCongr ((Fintype.card_coe U.val).trans U.property).symm).trans (Fintype.equivFin U.val).symm
      let v (U : support) (i : Fin (k + 2)) := (enum U i).val
      let Γm := torusFirstStepModePeriodLattice T
      let coord (p : Q) := -torusFirstStepModeQuotientEquiv T p
      let W (U : Finset (Fin (2 * d))) :=
        Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γm (coord ∘ Prod.fst ∘ out) U))
      let I (j : Fin (k + 2)) := (Fin (m + 1) → Γ) × {δ : Fin (k + 2) → Γ // δ j = 0}
      let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
      let exterior := torusFirstTreesTransformExternal K
        (torusFirstTreesPhysicalExternalVector ST cut y cB cW out)
      let actual (U : Finset (Fin (2 * d))) :=
        ∑ label, torusFirstStepBBFCoordinateSummand occ C (exterior ∘ l) U S h label
      let principal (U : support) (p : I 0) :=
        ∑ σ : Equiv.Perm (Fin (k + 2)),
          ((occ.wickSign * (contractionHistorySign h : ℂ)) *
            (monomialBasis d).coord U.val (ExteriorAlgebra.ιMulti ℂ (k + 2)
              (fun i => Pi.single (v U (σ i)) 1))) *
            (contractionCovarianceProduct (entry p.1 0) h *
              ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w (l i) (out (v U (σ i))).2
                (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * planarDet (entry p.1 0)
      ∀ (physical : Fin (m + 1) → TorusFirstTreesPlanarInput)
        (hphysical : ∀ i, (physical i).support = rgPlanarPatternSupportFinset (p i).1)
        (E : Finset CoefficientRgEdge) (Aₑ : CoefficientRgFiniteSource E),
        finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
          (T.scale : ℝ) / (12 * A.shapeConstant) →
      ∀ (root : Fin (m + 1)) (f : E), torusFirstStepSourceEdge f.val ∈ (physical root).edges →
      ∀ (ρ : ℝ), 0 ≤ ρ → ‖Aₑ‖ ≤ ρ →
      let hiₚ (i : Fin (m + 1)) :
          Set.InjOn (quotientHex Γ) ((physical i).support : Set HexVertex) := by simpa only [hphysical i] using hi i
      let qₜ i := (physical i).project T (hiₚ i)
      let source (D : CoefficientRgFiniteSource E) := ∏ i, (qₜ i).elim
        (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E D))
        (fun e => Complex.exp (torusFirstStepProjectSources T E D e) - 1)
      let row (U : support) (d : (Fin (m + 1) → Γ) × (Fin (k + 2) → Γ)) :=
        let P i := hmsosSampledUVTranslateInput (d.1 i).val (physical i)
        if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
          hmsosSampledUVPlanarSourceIncrement E Aₑ P *
            principal U (fun i => d.1 i - d.2 0, hmsosSampledUVPinnedOutputEquiv (k + 1) (fun j => d.2 j.succ - d.2 0))
        else 0
      let rate := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (24 * A.shapeConstant)))
      let budget := (∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))) *
        ((∏ i, rowMass i) * (((∏ i, R i) * ∏ j, B j) * ∏ i, legMass i))
      (∀ U, Summable (fun d => ‖row U d‖)) ∧
      (∑ U : support, W U.val * ‖(source Aₑ - source 0) * actual U.val - ∑' d, row U d‖) ≤
        (C₀ * (2 / η ^ 2) + 1) * rate * ((((m + 1 : ℕ) : ℝ) * E.card + 2) *
          hmsosSampledUVProjectedSourceMajorant T E ρ physical hiₚ * budget) := by
  intro Cg a cD ha haa hcD Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent n patch q rows columns hrows S hS h row col ST K C entry
    cube c₀ η hc₀ hη k d l occ hr hc hcompat out hout rB rW hrB hrW hf Γ R B rowMass legMass b w cB cW
    planarDet Q support enum v Γm coord W I x exterior actual principal
    physical hphysical E Aₑ hE root f hpin ρ hρ hA hiₚ qₜ source rowPlanar rate budget
  have hends i : s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
    simpa only [row, col, hr, hc] using
      contractionHistoryCompatible_get S.toList occ.blackVertex occ.whiteVertex h hcompat i
  have hcost := lastMode_movingCanonicalForest_diameterWeightedSignedCoordinate_le_allResiduals_of_fastBounds
    F hfast a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁
    hweights hkernel hExponent rows columns hrows S hS h c₀ η hc₀ hη
    l occ hr hc hcompat out hout rB rW hrB hrW hf 0
  have hshape := A.shapeConstant_pos
  have hrates : Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤ rate := by
    unfold rate
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have hleg (i : Fin (k + 2)) : 0 ≤ legMass i := by
    unfold legMass
    apply mul_nonneg (Real.exp_nonneg _)
    split
    · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hrW
    · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hrB _
  have hGram (j : Fin (q - S.toList.length)) : 0 ≤ B j := by
    unfold B
    split
    · exact zero_le_one
    · exact zero_le_one.trans (le_max_left _ _)
  have hrow (i : Fin S.toList.length) : 0 ≤ rowMass i := tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
  have hline : 0 ≤ ∏ i, rowMass i := Finset.prod_nonneg fun _ _ => hrow _
  have hgram : 0 ≤ (∏ i, R i) * ∏ j, B j := mul_nonneg
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => hGram _)
  have hlegs : 0 ≤ ∏ i, legMass i := Finset.prod_nonneg fun _ _ => hleg _
  have hsize : 0 ≤ ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ)) :=
    Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hbudget : 0 ≤ budget := mul_nonneg hsize (mul_nonneg hline (mul_nonneg hgram hlegs))
  have hC : 0 ≤ C₀ * (2 / η ^ 2) := by positivity [hfast.column_pos]
  have hwind : (∑ U : support, W U.val * ‖actual U.val - ∑' i, principal U i‖) ≤
      (C₀ * (2 / η ^ 2)) * rate * budget := by
    let ref (U : Finset (Fin (2 * d))) := if hu : U.card = k + 2 then
      ∑' i, principal ⟨U, hu⟩ i else 0
    calc
      _ ≤ ∑ U, W U * ‖actual U - ref U‖ := by
        have hsub (U : support) : ref U.val = ∑' i, principal U i := dite_eq_left U.property
        simp_rw [← hsub]
        rw [← Finset.sum_subtype (Finset.univ.filter (fun U : Finset (Fin (2 * d)) => U.card = k + 2))
          (by simp) (fun U => W U * ‖actual U - ref U‖)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun U _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      _ ≤ _ := by
        have hbound : (∑ U, W U * ‖actual U - ref U‖) ≤
            ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
              ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))) *
            (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) * ∏ i, legMass i := hcost.2
        refine hbound.trans ?_
        unfold budget
        rw [show ((C₀ * (2 / η ^ 2)) * _) * _ * _ * _ * _ =
          ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
            ((∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))) *
              ((∏ i, rowMass i) * (((∏ i, R i) * ∏ j, B j) * ∏ i, legMass i))) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrates hC) hbudget
  have hEnum (U : support) : Function.Injective (v U) :=
    Subtype.val_injective.comp (enum U).injective
  have hEnumImage (U : support) : Finset.univ.image (v U) = U.val := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact (enum U i).property
    · intro hj
      exact Finset.mem_image.mpr ⟨(enum U).symm ⟨j, hj⟩, Finset.mem_univ _,
        congrArg Subtype.val ((enum U).apply_symm_apply ⟨j, hj⟩)⟩
  have hprincipal := hmsosSampledUVSelectedPrincipal_sourcePathMass_le_of_matchedKernel (k := k + 1)
    A T hT L M p hi hsmall physical hphysical root a cD ha.le hcD F z cut y hy₀ hy₁ hy₂
    D a₁ hweights hkernel (by linarith) rB rW hrB hrW hf c₀ Cg hc₀ out hout
    rows columns l occ S hS h hends v hEnum hEnumImage 0
  have hnonempty (v : Fin (m + 1)) : (physical v).support.Nonempty := by
    rw [hphysical]
    obtain ⟨e, he⟩ := (p v).1.nonempty
    exact ⟨e.1, Finset.mem_biUnion.mpr ⟨e, (p v).1.2.1.mem_toFinset.mpr he, by simp⟩⟩
  let cost (i : I 0) :=
    let site v := (hmsosSampledUVTranslateInput (i.1 v - i.1 root : Γ).val
      (physical v)).support.image Prod.fst
    (∏ j, Real.exp (a * Real.sqrt (finsetPairDist torusFirstStepHexNorm
      (site (row j).1) (site (col j).1) 0))) *
      ∏ v, Real.exp (a * Real.sqrt (finsetDiam torusFirstStepHexNorm (site v)))
  have hmass : (∑ U : support, ∑' i : I 0, (cost i * W U.val) * ‖principal U i‖) ≤ budget := by
    refine hprincipal.2.trans ?_
    calc
      _ = (∏ i, Real.exp (a * Real.sqrt (torusFirstStepPatternDiam L M p i) +
          2 * cD * (rgPlanarPatternSize (p i).1 : ℝ))) *
            (((∏ i, R i) * ∏ j, B j) * ((∏ i, rowMass i) * ∏ i, legMass i)) := by ring
      _ ≤ (∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))) *
          (((∏ i, R i) * ∏ j, B j) * ((∏ i, rowMass i) * ∏ i, legMass i)) :=
        mul_le_mul_of_nonneg_right (hmsosSampledUVSourcePathVertexReserve_le L M p a cD η ha.le hη.le)
          (mul_nonneg hgram (mul_nonneg hline hlegs))
      _ = _ := by unfold budget; ring
  simpa only [Finset.mem_univ, true_implies, Function.comp_apply] using
    hmsosSampledUVEmbeddedOutputMass_le_of_commonBudget (m := k)
      A T hT S hS (fun i => (row i).1) (fun i => (col i).1) hends
      E Aₑ hE Finset.univ (W ∘ Subtype.val) (fun _ _ => Real.exp_pos _)
      physical hnonempty hiₚ root f hpin ρ hρ hA a ha.le (actual ∘ Subtype.val)
      (C₀ * (2 / η ^ 2)) budget hC hbudget principal hwind (fun U _ => hprincipal.1 U) hmass

end TiltedIsing.Impl.Transfer

end
