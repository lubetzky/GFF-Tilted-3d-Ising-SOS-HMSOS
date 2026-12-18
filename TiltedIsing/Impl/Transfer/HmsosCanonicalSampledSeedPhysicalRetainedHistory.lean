-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalAssignments
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalWindow
import Mathlib.Tactic

/-! # A signed principal history on the actual retained exterior support -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Read the principal history in the enumeration of the actual retained
support. The exterior assignments have that support even after casting
the degree and permuting the slots. The covariance and exterior lines are
still evaluated relative to the first absolute output lift.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalBBFHistoryEntry_eq_on_retainedSupport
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
    (δ : Fin (m + 2) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (Z : Fin (r + 1) → rgPeriodLattice T.basis) (rExt : ℝ) :
    let Γ := rgPeriodLattice T.basis
    let out := torusFirstStepImageSiteEquiv T
    let enum := hmsosSampledUVRetainedSupportEnumeration U hU
    let o (j : Fin (m + 2)) : HexVertex :=
      (infraredTorusImageEquiv Γ ((out (enum j).val).1, 0), (out (enum j).val).2)
    let word j := torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let X := Finset.univ.image word
    let dW := firstTreeSupportWindowSize sites X
    ∀ (gen : Fin (m + 2) → Fin (2 * dW)),
      Function.Injective gen →
      (∀ j, firstTreeWindowOutput sites dW (gen j) = word j) →
      Finset.univ.image gen = firstTreeWindowLabels sites dW X →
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
    let row (i : Fin q) := idx (firstTreeRoleBlackSlot role hb i)
    let col (j : Fin q) := idx (firstTreeRoleWhiteSlot role hb j)
    let slot (i : Fin e) := label (firstTreeRoleExternalSlot role hb i)
    let rows i := firstTreePatchEnum n (row i)
    let cols j := firstTreePatchEnum n (col j)
    let C v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let lift v := Z v - δ 0
    let entry : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ b, C (cols j).1 b (cols j).2 * lastMode_movingFastPairImage T fast z y
        ((patch (cols j).1).black b + (lift (cols j).1).val)
        ((patch (rows i).1).white (rows i).2 + (lift (rows i).1).val) 0
    let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
    let Sz v := (patch v).translate (Z v).val
    let Cw := firstStepFamilyPatchCovariance Sz D member
    let external := firstStepFamilyPatchConvolutionVector Sz D member 1 (firstTreeWindowSite sites dW)
    hmsosSampledUVPlanarProjectionPhase out y rExt X *
        (initialEndpoint_supportSign sites X * prefactors.plane *
          hmsosSampledUVBBFHistoryEntry Cw wordsFamily colour idx idx (external ∘ label) gen hist) =
      if hdegree : U.card = e then
        let cast := finCongr (hdegree.symm.trans hU)
        let g (j : Fin e) := (hmsosSampledUVRetainedSupportEnumeration U hdegree j).val
        let exterior (σ : Equiv.Perm (Fin e)) := ∏ j, lastModeUltravioletLiftedExternalEntry C cut y
          (rExt / Real.sqrt cut.cutoff.d.val) (rExt * Real.sqrt cut.cutoff.d.val)
          (fun v => (patch v).black) (fun v => (patch v).white)
          (slot j) (out (g (σ j))).2 (infraredTorusImageEquiv Γ ((out (g (σ j))).1, 0))
          (lift (slot j).1.1) (δ (cast (σ j)) - δ 0)
        prefactors.torus * ∑ σ : Equiv.Perm (Fin e),
          (((a.wickSign * (contractionHistorySign h : ℂ)) *
            (monomialBasis (torusFirstStepSiteCount T)).coord U
              (ExteriorAlgebra.ιMulti ℂ e (fun j => Pi.single (g (σ j)) 1))) *
            (contractionCovarianceProduct entry h * exterior σ)) * residual
      else 0 := by
  intro Γ out enum o word X dW gen hgen hk hlabels n patch words label idx colour wordsFamily
    hist P hb S h role q e a row col slot rows cols C lift entry residual Sz Cw external
  obtain ⟨ho, hinj, himage, _⟩ := hmsosSampledUVRetainedSupport_windowLabels T sites U hU
  have H := hmsosSampledUVPhysicalBBFHistoryEntry_eq_of_externalDegree F T hT L M cut hprofile
    fast z hs y hy₀ hy₁ hy₂ D member hw hd hkernel hm p hi hsmall prefactors
    o hinj δ sites Z rExt gen hgen hk hlabels hist
  refine H.trans ?_
  by_cases hdegree : U.card = e
  · have he : e = m + 2 := hdegree.symm.trans hU
    rw [dite_eq_left he, dite_eq_left hdegree]
    apply congrArg (prefactors.torus * ·)
    apply Finset.sum_congr rfl
    intro σ _
    let cast := finCongr he
    let g (j : Fin e) := (hmsosSampledUVRetainedSupportEnumeration U hdegree j).val
    have hpos (j : Fin e) : (enum (cast j)).val = g j := by
      have heng := hmsosSampledUVRetainedSupportEnumeration_finCongr U hdegree he
      exact congrArg (fun k : Fin e ≃ U => (k j).val) heng
    have hindex (j : Fin e) :
        (torusFirstStepImageSiteEquiv T).symm
          (quotientHex (rgPeriodLattice T.basis) (o ((finCongr he) j))) = g j := by
      change out.symm (quotientHex Γ (o (cast j))) = g j
      rw [ho, Equiv.symm_apply_apply, hpos]
    have hfin : Finset.univ.image ((⇑(torusFirstStepImageSiteEquiv T).symm ∘
        quotientHex (rgPeriodLattice T.basis) ∘ o) ∘ (σ.trans (finCongr he))) = U := by
      rw [← Finset.image_image, Finset.image_univ_of_surjective (σ.trans cast).surjective]
      exact himage
    have hsrc (j : Fin e) : o ((finCongr he) j) =
        (infraredTorusImageEquiv Γ ((out (g j)).1, 0), (out (g j)).2) := by
      change (infraredTorusImageEquiv Γ ((out (enum (cast j)).val).1, 0), (out (enum (cast j)).val).2) = _
      rw [hpos]
    simp only [hfin, Equiv.trans_apply]
    refine congrArg₂ (· * ·) ?_ rfl
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg₂ (· * ·) rfl ?_
      apply congrArg ((monomialBasis (torusFirstStepSiteCount T)).coord U)
      apply congrArg (ExteriorAlgebra.ιMulti ℂ e)
      funext j
      exact congrArg (fun k => Pi.single k (1 : ℂ)) (hindex (σ j))
    · refine congrArg₂ (· * ·) rfl ?_
      apply Finset.prod_congr rfl
      intro j _
      exact congrArg (fun u : HexVertex => lastModeUltravioletLiftedExternalEntry C cut y
        (rExt / Real.sqrt cut.cutoff.d.val) (rExt * Real.sqrt cut.cutoff.d.val)
        (fun v => (patch v).black) (fun v => (patch v).white) (slot j) u.2 u.1
        (lift (slot j).1.1) (δ (cast (σ j)) - δ 0)) (hsrc (σ j))
  · have he : e ≠ m + 2 := fun he => hdegree (hU.trans he.symm)
    rw [dite_eq_right he, dite_eq_right hdegree]

end TiltedIsing.Impl.Transfer

end
