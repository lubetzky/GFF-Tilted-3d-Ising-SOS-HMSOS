-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalPeriodSum
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedMatchedTuple
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingImage
import Mathlib.Tactic

/-! # The signed planar history sum supplied by the matched UV estimate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Use the matched estimate's summability on the actual planar window of
one labelled input. After the exterior period reindexing, the entire
planar history sum uses the same connected torus prefactor as the
matched estimate. The source still uses the absolute input periods.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalRegularHistorySum_eq_matched_of_fastBounds
    [LinearOrder FieldOccurrence]
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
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
    ∀ {ι : Type} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * (a + cD) ≤ C₁.rowExponent →
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    ∀ (ε r : ℝ), 0 ≤ ε → 0 ≤ r →
      r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ ε →
      C₁.scale = cut.cutoff.d.1 →
      (∀ k, D.externalMultiplier a₁ k = firstStepFamilyPeriodicExternal
        cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
      2 * cD ≤ C₁.externalExponent →
    let d := torusFirstStepSiteCount T
    let out := torusFirstStepImageSiteEquiv T
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i)
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let Γ := rgPeriodLattice T.basis
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    let choice := {Q : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
      firstTreeRoleCount (firstTreeChoiceRole colour Q) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour Q) .fastBlack}
    let role (Q : choice) := firstTreeChoiceRole colour Q.val
    let q (Q : choice) := firstTreeRoleCount (role Q) .fastBlack
    let e (Q : choice) := firstTreeRoleCount (role Q) .external
    let occ (Q : choice) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role Q) Q.property)
    let rows (Q : choice) (i : Fin (q Q)) := (label (firstTreeRoleBlackSlot (role Q) Q.property i)).1
    let cols (Q : choice) (i : Fin (q Q)) := (label (firstTreeRoleWhiteSlot (role Q) Q.property i)).1
    let slot (Q : choice) := label ∘ firstTreeRoleExternalSlot (role Q) Q.property
    let cB := r / Real.sqrt cut.cutoff.d.1
    let cW := r * Real.sqrt cut.cutoff.d.1
    let b i j := (patch i).black j
    let w i j := (patch i).white j
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let entry (Q : choice) (Z : Fin (m + 1) → Γ) : Matrix (Fin (q Q)) (Fin (q Q)) ℂ :=
      fun i j => ∑ l, K (cols Q j).1 l (cols Q j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols Q j).1 l + (Z (cols Q j).1).val)
          (w (rows Q i).1 (rows Q i).2 + (Z (rows Q i).1).val) 0
    let pin (Q : choice) (he : 2 ≤ e Q) : Fin (e Q) := ⟨0, by omega⟩
    let principal (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (he : 2 ≤ e Q)
        (U : {U : Finset (Fin (2 * d)) // U.card = e Q})
        (u : (Fin (m + 1) → Γ) × {δ : Fin (e Q) → Γ // δ (pin Q he) = 0}) :=
      let enum : Fin (e Q) ≃ U.val :=
        (finCongr ((Fintype.card_coe U.val).trans U.property).symm).trans (Fintype.equivFin U.val).symm
      let v (i : Fin (e Q)) := (enum i).val
      let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S (occ Q).blackVertex (occ Q).whiteVertex (entry Q u.1) s h).det
      ∑ σ : Equiv.Perm (Fin (e Q)),
        (((occ Q).wickSign * (contractionHistorySign h : ℂ)) *
          (monomialBasis d).coord U.val
            (ExteriorAlgebra.ιMulti ℂ (e Q) (fun i => Pi.single (v (σ i)) 1))) *
        (contractionCovarianceProduct (entry Q u.1) h *
          ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w
            (slot Q i) (out (v (σ i))).2 (x (v (σ i))) (u.1 (slot Q i).1.1) (u.2.val (σ i))) * det
    let histories (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList (occ Q).blackVertex (occ Q).whiteVertex
    ∀ (physical : Fin (m + 1) → TorusFirstTreesPlanarInput)
        (hphysical : ∀ i, (physical i).support = rgPlanarPatternSupportFinset (p i).1)
        (E : Finset CoefficientRgEdge) (Aₑ : CoefficientRgFiniteSource E),
        finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
          (T.scale : ℝ) / (12 * A.shapeConstant) →
    ∀ (root : Fin (m + 1)) (f : E), torusFirstStepSourceEdge f.val ∈ (physical root).edges →
    ∀ (ρ : ℝ), 0 ≤ ρ → ‖Aₑ‖ ≤ ρ →
    let planeLift (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (he : 2 ≤ e Q)
        (U : {U : Finset (Fin (2 * d)) // U.card = e Q})
        (d : (Fin (m + 1) → Γ) × (Fin (e Q) → Γ)) :=
      let P v := hmsosSampledUVTranslateInput (d.1 v).val (physical v)
      if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
        hmsosSampledUVPlanarSourceIncrement E Aₑ P *
          principal Q S h he U (fun v => d.1 v - d.2 (pin Q he),
            ⟨fun j => d.2 j - d.2 (pin Q he), sub_self _⟩)
      else 0
    let plane (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))) :=
      if he : 2 ≤ e Q ∧ U.card = e Q then ∑' d, planeLift Q S h he.1 ⟨U, he.2⟩ d else 0
    ∀ (bare : Fin (m + 1) → ℂ) (phase : Fin (m + 1) → ℂ), (∀ v, ‖phase v‖ = 1) →
    let prefactor := (↑((m + 1).factorial) : ℂ)⁻¹ * ∏ v, phase v * (bare v / (K v).det)
    ∀ (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y)),
      prefactors.torus = prefactor →
    ∀ (_hprofile : cut.profile = firstParametersProfile) (sites : ℕ ≃ HexCoord)
      (U : Finset (Fin (2 * d))) {degree : ℕ} (hU : U.card = degree + 2),
    let enum := hmsosSampledUVRetainedSupportEnumeration U hU
    let o (j : Fin (degree + 2)) : HexVertex := (x (enum j).val, (out (enum j).val).2)
    let I := (Fin (m + 1) → Γ) × (Fin (degree + 2) → Γ)
    let word (δ : Fin (degree + 2) → Γ) j :=
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let X δ := Finset.univ.image (word δ)
    let window δ := firstTreeSupportWindowSize sites (X δ)
    ∀ (gen : (δ : Fin (degree + 2) → Γ) → Fin (degree + 2) → Fin (2 * window δ)),
      (∀ δ, Function.Injective (gen δ)) →
      (∀ δ j, firstTreeWindowOutput sites (window δ) (gen δ j) = word δ j) →
      (∀ δ, Finset.univ.image (gen δ) = firstTreeWindowLabels sites (window δ) (X δ)) →
    let idx := firstTreePatchSlotIndex n
    let H := HmsosSampledUVBBFHistoryIndex (firstTreeInputWordFamily words) colour
    let actual (hist : H) (d : I) :=
      let P v := hmsosSampledUVTranslateInput (d.1 v).val (physical v)
      let Sz v := (patch v).translate (d.1 v).val
      let Cv := firstStepFamilyPatchCovariance Sz D a₁
      let external := firstStepFamilyPatchConvolutionVector Sz D a₁ 1 (firstTreeWindowSite sites (window d.2))
      if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
        hmsosSampledUVPlanarProjectionPhase out y r (X d.2) *
          hmsosSampledUVPlanarSourceIncrement E Aₑ P *
          initialEndpoint_supportSign sites (X d.2) * prefactors.plane *
            hmsosSampledUVBBFHistoryEntry Cv (firstTreeInputWordFamily words) colour idx idx
              (external ∘ label) (gen d.2) hist
      else 0
    (∀ hist, Summable (fun d => ‖actual hist d‖)) ∧
      (∑ hist, ∑' d, actual hist d) =
        prefactor * ∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, plane Q S h U := by
  intro a cD ha haa hcD Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent c₀ η hc₀ hη ε r hε hr hre hd hm hExt d out
    n patch ST K Γ words label colour choice role q e occ rows cols slot cB cW b w x entry
    pin principal histories physical hphysical E Aₑ hE root f hsource ρ hρ hA planeLift plane
    bare phase hphase prefactor prefactors hpref hprofile sites U degree hU enum o I word X window
    gen hgen hloc hlabels idx H actual
  obtain ⟨_, hs, _⟩ := hmsosSampledUVMatchedTuple_regularMass_le_of_fastBounds
    F hfast a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    D a₁ hweights hkernel hExponent c₀ η hc₀ hη ε r hε hr hre hd hm hExt out out.injective
    physical hphysical E Aₑ hE root f hsource ρ hρ hA bare phase hphase
  have hread (hist : H) :
      Summable (fun d => ‖actual hist d‖) ∧ (∑' d, actual hist d) =
        prefactor * plane hist.1 hist.2.1.val hist.2.2.val U := by
    have H₀ := hmsosSampledUVPhysicalHistory_tsum_eq_principal_of_summable A T hT L M
      cut hprofile F z (movingFastSpatialMatrixElement_summable F z) y hy₀ hy₁ hy₂
      D a₁ hweights hd hkernel hm p hi hsmall prefactors U hU sites r physical E Aₑ gen hgen hloc hlabels hist
    have H₁ := H₀ (by
      intro hdegree
      have hdegree' : U.card = e hist.1 := hdegree
      have hsize : 2 ≤ e hist.1 := by omega
      change Summable (fun d => ‖planeLift hist.1 hist.2.1.val hist.2.2.val hsize ⟨U, hdegree'⟩ d‖)
      exact hs hist.1 hist.2.1.val hist.2.1.property hist.2.2.val hist.2.2.property
        hsize ⟨U, hdegree'⟩)
    refine ⟨H₁.1, ?_⟩
    refine H₁.2.trans ?_
    let Q : choice := hist.1
    let S := hist.2.1.val
    let h := hist.2.2.val
    let principalSum (hdegree : U.card = e Q) :=
      let hsize : 2 ≤ e Q := by omega
      ∑' d, planeLift Q S h hsize ⟨U, hdegree⟩ d
    change (if hdegree : U.card = e Q then prefactors.torus * principalSum hdegree else 0) =
      prefactor * plane Q S h U
    by_cases hdegree : U.card = e Q
    · have hsize : 2 ≤ e Q := by omega
      have hboth : 2 ≤ e Q ∧ U.card = e Q := ⟨hsize, hdegree⟩
      have heq : plane Q S h U = principalSum hdegree := by
        unfold plane principalSum
        exact dite_eq_left hboth
      calc
        _ = prefactors.torus * principalSum hdegree := dite_eq_left hdegree
        _ = prefactor * principalSum hdegree := congrArg (· * principalSum hdegree) hpref
        _ = _ := congrArg (prefactor * ·) heq.symm
    · have heq : plane Q S h U = 0 := by
        unfold plane
        exact dite_eq_right (fun hv : 2 ≤ e Q ∧ U.card = e Q => hdegree hv.2)
      calc
        _ = 0 := dite_eq_right hdegree
        _ = prefactor * 0 := (mul_zero _).symm
        _ = _ := congrArg (prefactor * ·) heq.symm
  refine ⟨fun hist => (hread hist).1, ?_⟩
  let row (hist : H) := plane hist.1 hist.2.1.val hist.2.2.val U
  refine (Finset.sum_congr rfl (fun hist _ => (hread hist).2)).trans
    ((Finset.mul_sum Finset.univ row prefactor).symm.trans (congrArg (prefactor * ·) ?_))
  unfold row
  unfold H HmsosSampledUVBBFHistoryIndex
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro Q _
  rw [Fintype.sum_sigma]
  change (∑ S : {S // S ∈ wickSpanningTrees}, ∑ h : {h // h ∈ histories Q S.val},
    plane Q S.val h.val U) = _
  refine (Finset.sum_congr rfl (fun S _ =>
    Finset.sum_coe_sort (histories Q S.val) (fun h => plane Q S.val h U))).trans ?_
  exact Finset.sum_coe_sort wickSpanningTrees (fun S => ∑ h ∈ histories Q S, plane Q S h U)

end TiltedIsing.Impl.Transfer

end
