-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedMatchedHistory
import Mathlib.Tactic

/-! # A signed matched history in its actual external degree -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Read the signed matched-history comparison at the actual number of
external slots of a balanced choice. Its relative periods are obtained
by subtracting the period of the first output. This exposes the chart
used in the physical finite sum over BBF choices (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVMatchedHistory_regularMass_le_of_externalDegree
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
    ∀ {e d : ℕ} (he : 2 ≤ e) (l : Fin e → FirstTreePatchLabel n)
      (occ : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + e))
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
      let Γm := torusFirstStepModePeriodLattice T
      let coord (p : Q) := -torusFirstStepModeQuotientEquiv T p
      let W (U : Finset (Fin (2 * d))) :=
        Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γm (coord ∘ Prod.fst ∘ out) U))
      let pin : Fin e := ⟨0, by omega⟩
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
      let row (U : support) (d : (Fin (m + 1) → Γ) × (Fin e → Γ)) :=
        let P i := hmsosSampledUVTranslateInput (d.1 i).val (physical i)
        if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
          hmsosSampledUVPlanarSourceIncrement E Aₑ P *
            principal U (fun i => d.1 i - d.2 pin, ⟨fun j => d.2 j - d.2 pin, sub_self _⟩)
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
    cube c₀ η hc₀ hη e d he
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  rw [add_comm] at hk
  subst e
  intro l occ hr hc hcompat out hout rB rW hrB hrW hf Γ R B rowMass legMass b w cB cW
    planarDet Q support enum v Γm coord W pin I x exterior actual principal
    physical hphysical E Aₑ hE root f hsource ρ hρ hA hiₚ qₜ source planarRow rate budget
  have hzero : pin = 0 := Fin.ext (by simp [pin])
  have hpin (z : Fin (k + 2) → rgPeriodLattice T.basis) :
      hmsosSampledUVPinnedOutputEquiv (k + 1) (fun j => z j.succ - z 0) =
        (⟨fun j => z j - z 0, sub_self _⟩ :
          {δ : Fin (k + 2) → rgPeriodLattice T.basis // δ 0 = 0}) := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (sub_self _).symm
    · rfl
  have hresult := hmsosSampledUVMatchedHistory_regularMass_le_of_fastBounds
    F hfast a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    D a₁ hweights hkernel hExponent rows columns hrows S hS h c₀ η hc₀ hη
    l occ hr hc hcompat out hout rB rW hrB hrW hf
    physical hphysical E Aₑ hE root f hsource ρ hρ hA
  simpa only [hpin, planarRow, hzero] using hresult

end TiltedIsing.Impl.Transfer

end
