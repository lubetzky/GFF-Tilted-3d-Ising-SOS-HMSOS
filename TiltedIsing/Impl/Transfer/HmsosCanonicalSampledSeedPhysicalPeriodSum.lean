-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalRetainedHistory
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedEmbeddedHistory
import Mathlib.Tactic

/-! # Summing a signed planar history over physical periods -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Transport the absolute exterior period sum to the degree of the
particular compatible BBF history. If the degrees differ, every term
vanishes. Otherwise the physical sum has the signed principal row, with
the source increment evaluated before recentering the exterior periods.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalHistory_tsum_eq_principal_of_summable
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement fast z x‖))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (member : ι)
    (hw : D.weights = cut.cutoff.weights) (hd : Cf.scale = cut.cutoff.d.val)
    (hkernel : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
    (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) {m : ℕ} (hU : U.card = m + 2)
    (sites : ℕ ≃ HexCoord) (rExt : ℝ)
    (physical : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    let Γ := rgPeriodLattice T.basis
    let out := torusFirstStepImageSiteEquiv T
    let enum := hmsosSampledUVRetainedSupportEnumeration U hU
    let o (j : Fin (m + 2)) : HexVertex :=
      (infraredTorusImageEquiv Γ ((out (enum j).val).1, 0), (out (enum j).val).2)
    let I := (Fin (r + 1) → Γ) × (Fin (m + 2) → Γ)
    let word (δ : Fin (m + 2) → Γ) j :=
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let X δ := Finset.univ.image (word δ)
    let dW δ := firstTreeSupportWindowSize sites (X δ)
    ∀ (gen : (δ : Fin (m + 2) → Γ) → Fin (m + 2) → Fin (2 * dW δ)),
      (∀ δ, Function.Injective (gen δ)) →
      (∀ δ j, firstTreeWindowOutput sites (dW δ) (gen δ j) = word δ j) →
      (∀ δ, Finset.univ.image (gen δ) = firstTreeWindowLabels sites (dW δ) (X δ)) →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    let colour j := (label j).2
    let wordsFamily := firstTreeInputWordFamily words
    ∀ (hist : HmsosSampledUVBBFHistoryIndex wordsFamily colour),
    let P := hist.1.val
    let hb := hist.1.property
    let S := hist.2.1.val
    let h := hist.2.2.val
    let role := firstTreeChoiceRole colour P
    let q := firstTreeRoleCount role .fastBlack
    let e := firstTreeRoleCount role .external
    let a := firstTreeOccurrenceRelabel wordsFamily (firstTreeBalancedRoleEnum role hb)
    let rows (i : Fin q) := (label (firstTreeRoleBlackSlot role hb i)).1
    let cols (j : Fin q) := (label (firstTreeRoleWhiteSlot role hb j)).1
    let slot (i : Fin e) := label (firstTreeRoleExternalSlot role hb i)
    let C v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let source (Z : Fin (r + 1) → Γ) :=
      fun v => hmsosSampledUVTranslateInput (Z v).val (physical v)
    let embedded (Z : Fin (r + 1) → Γ) := Set.InjOn (QuotientAddGroup.mk' Γ)
      (hmsosSampledUVInputCells (source Z) : Set HexCoord)
    let actual (d : I) :=
      let Sz v := (patch v).translate (d.1 v).val
      let Cw := firstStepFamilyPatchCovariance Sz D member
      let external := firstStepFamilyPatchConvolutionVector Sz D member 1
        (firstTreeWindowSite sites (dW d.2))
      if embedded d.1 then
        hmsosSampledUVPlanarProjectionPhase out y rExt (X d.2) *
          hmsosSampledUVPlanarSourceIncrement E A (source d.1) *
          initialEndpoint_supportSign sites (X d.2) * prefactors.plane *
          hmsosSampledUVBBFHistoryEntry Cw wordsFamily colour idx idx (external ∘ label) (gen d.2) hist
      else 0
    let principal (hdegree : U.card = e) (d : (Fin (r + 1) → Γ) × (Fin e → Γ)) :=
      let g (j : Fin e) := (hmsosSampledUVRetainedSupportEnumeration U hdegree j).val
      let pin : Fin e := ⟨0, by omega⟩
      let lift v := d.1 v - d.2 pin
      let entry : Matrix (Fin q) (Fin q) ℂ := fun i j =>
        ∑ b, C (cols j).1 b (cols j).2 * lastMode_movingFastPairImage T fast z y
          ((patch (cols j).1).black b + (lift (cols j).1).val)
          ((patch (rows i).1).white (rows i).2 + (lift (rows i).1).val) 0
      let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
      if embedded d.1 then
        hmsosSampledUVPlanarSourceIncrement E A (source d.1) *
          (∑ σ : Equiv.Perm (Fin e),
            let exterior := ∏ j, lastModeUltravioletLiftedExternalEntry C cut y
              (rExt / Real.sqrt cut.cutoff.d.val) (rExt * Real.sqrt cut.cutoff.d.val)
              (fun v => (patch v).black) (fun v => (patch v).white)
              (slot j) (out (g (σ j))).2 (infraredTorusImageEquiv Γ ((out (g (σ j))).1, 0))
              (lift (slot j).1.1) (d.2 (σ j) - d.2 pin)
            (((a.wickSign * (contractionHistorySign h : ℂ)) *
              (monomialBasis (torusFirstStepSiteCount T)).coord U
                (ExteriorAlgebra.ιMulti ℂ e (fun j => Pi.single (g (σ j)) 1))) *
              (contractionCovarianceProduct entry h * exterior)) * residual)
      else 0
    (∀ hdegree, Summable (fun d => ‖principal hdegree d‖)) →
      Summable (fun d => ‖actual d‖) ∧
        (∑' d, actual d) =
          if hdegree : U.card = e then prefactors.torus * ∑' d, principal hdegree d else 0 := by
  intro Γ out enum o I word X dW gen hgen hloc hlabels n patch words label idx colour wordsFamily
    hist P hb S h role q e a rows cols slot C source embedded actual principal hsPr
  have hpoint (d : I) := hmsosSampledUVPhysicalBBFHistoryEntry_eq_on_retainedSupport
    F T hT L M cut hprofile fast z hs y hy₀ hy₁ hy₂ D member hw hd hkernel hm p hi hsmall
    prefactors U hU d.2 sites d.1 rExt (gen d.2) (hgen d.2) (hloc d.2) (hlabels d.2) hist
  let enumeratedRows (i : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleBlackSlot role hb i))
  let enumeratedCols (j : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleWhiteSlot role hb j))
  have hrows : enumeratedRows = rows := funext fun _ =>
    (firstTreePatchEnum n).apply_symm_apply _
  have hcols : enumeratedCols = cols := funext fun _ =>
    (firstTreePatchEnum n).apply_symm_apply _
  by_cases hdegree : U.card = e
  · let cast : Fin e ≃ Fin (m + 2) := finCongr (hdegree.symm.trans hU)
    let lifts : I ≃ (Fin (r + 1) → Γ) × (Fin e → Γ) :=
      (Equiv.refl _).prodCongr (cast.symm.arrowCongr (Equiv.refl Γ))
    have hcast : cast ⟨0, by omega⟩ = 0 := Fin.ext rfl
    have hentry (d : I) : actual d = prefactors.torus * principal hdegree (lifts d) := by
      have H := hpoint d
      dsimp only at H
      rw [dite_eq_left hdegree] at H
      unfold actual principal
      change (if embedded d.1 then _ else _) = prefactors.torus * (if embedded d.1 then _ else _)
      by_cases hd' : embedded d.1
      · rw [ite_eq_left hd', ite_eq_left hd']
        have heval (j : Fin e) : (lifts d).2 j = d.2 (cast j) := rfl
        have hinput : (lifts d).1 = d.1 := rfl
        simp only [heval, hcast, hinput]
        refine (show _ = hmsosSampledUVPlanarSourceIncrement E A (source d.1) *
            (hmsosSampledUVPlanarProjectionPhase out y rExt (X d.2) *
              (initialEndpoint_supportSign sites (X d.2) * prefactors.plane *
                hmsosSampledUVBBFHistoryEntry _ wordsFamily colour idx idx _ _ hist)) by ring).trans ?_
        rw [H]
        let increment := hmsosSampledUVPlanarSourceIncrement E A (source d.1)
        let g (j : Fin e) := (hmsosSampledUVRetainedSupportEnumeration U hdegree j).val
        let lift v := d.1 v - d.2 0
        let kernel (R B : Fin q → Σ v, Fin (n v)) : Matrix (Fin q) (Fin q) ℂ :=
          fun i j => ∑ b, C (B j).1 b (B j).2 * lastMode_movingFastPairImage T fast z y
            ((patch (B j).1).black b + (lift (B j).1).val)
            ((patch (R i).1).white (R i).2 + (lift (R i).1).val) 0
        let signed (entry : Matrix (Fin q) (Fin q) ℂ) :=
          let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
          ∑ σ : Equiv.Perm (Fin e),
            let exterior := ∏ j, lastModeUltravioletLiftedExternalEntry C cut y
              (rExt / Real.sqrt cut.cutoff.d.val) (rExt * Real.sqrt cut.cutoff.d.val)
              (fun v => (patch v).black) (fun v => (patch v).white)
              (slot j) (out (g (σ j))).2 (infraredTorusImageEquiv Γ ((out (g (σ j))).1, 0))
              (lift (slot j).1.1) (d.2 (cast (σ j)) - d.2 0)
            (((a.wickSign * (contractionHistorySign h : ℂ)) *
              (monomialBasis (torusFirstStepSiteCount T)).coord U
                (ExteriorAlgebra.ιMulti ℂ e (fun j => Pi.single (g (σ j)) 1))) *
              (contractionCovarianceProduct entry h * exterior)) * residual
        change increment * (prefactors.torus * signed (kernel enumeratedRows enumeratedCols)) =
          prefactors.torus * (increment * signed (kernel rows cols))
        rw [hrows, hcols, mul_left_comm]
      · simp only [ite_eq_right hd', mul_zero]
    rw [dite_eq_left hdegree]
    constructor
    · simp only [hentry, norm_mul]
      exact ((lifts.summable_iff.mpr (hsPr hdegree)).mul_left ‖prefactors.torus‖)
    · simp only [hentry, tsum_mul_left, lifts.tsum_eq]
  · have hzero (d : I) : actual d = 0 := by
      have H := hpoint d
      dsimp only at H
      rw [dite_eq_right hdegree] at H
      unfold actual
      split
      · calc
          _ = hmsosSampledUVPlanarSourceIncrement E A (source d.1) *
              (hmsosSampledUVPlanarProjectionPhase out y rExt (X d.2) *
                (initialEndpoint_supportSign sites (X d.2) * prefactors.plane *
                  hmsosSampledUVBBFHistoryEntry _ wordsFamily colour idx idx _ _ hist)) := by ring
          _ = 0 := by rw [H, mul_zero]
      · rfl
    simp only [hzero, norm_zero, summable_zero, tsum_zero, dite_eq_right hdegree, and_self]

end TiltedIsing.Impl.Transfer

end
