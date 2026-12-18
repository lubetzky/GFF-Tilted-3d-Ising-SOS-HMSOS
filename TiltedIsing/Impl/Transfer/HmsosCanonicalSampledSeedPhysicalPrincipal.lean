-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedAbsoluteHistory
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedProjectionPhase
import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarFamily
import Mathlib.Tactic

/-! # The principal history in the physical planar output row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The signed principal history equals the actual selected planar
history after projection of its absolute exterior support. The
covariance, external multiplier, and balance scale are those of the
same moving first integration. The scalar prefactors still include
the input slot-phase identity (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPhysicalPrincipalHistory_eq_of_matchedKernel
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
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot
      (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))))))
    (hb : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack)
    (a : GaussianOccurrenceFamily (Fin (r + 1))
      (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external))
    (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    {m : ℕ} (o : Fin (m + 2) → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (δ : Fin (m + 2) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (gen : Fin (m + 2) → Fin (2 * dW))
    (hgen : Function.Injective gen)
    (hk : ∀ i, firstTreeWindowOutput sites dW (gen i) =
      firstTreePlanarOccurrence ((o i).1 + (δ i).val, !(o i).2))
    (σ : Fin (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) ≃ Fin (m + 2))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (rExt : ℝ) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    let colour j := (label j).2
    let role := firstTreeChoiceRole colour P
    let q := firstTreeRoleCount role .fastBlack
    let e := firstTreeRoleCount role .external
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
    let exterior := ∏ j, lastModeUltravioletLiftedExternalEntry C cut y
      (rExt / Real.sqrt cut.cutoff.d.val) (rExt * Real.sqrt cut.cutoff.d.val)
      (fun v => (patch v).black) (fun v => (patch v).white)
      (slot j) (o (σ j)).2 (o (σ j)).1 (lift (slot j).1.1) (δ (σ j) - δ 0)
    let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
    let out := torusFirstStepImageSiteEquiv T
    let v := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ o
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (v ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (v (σ j)) 1))
    let X := Finset.univ.image (fun j => torusFirstStepImageOutputOccurrence
      ((o j).1 + (δ j).val, (o j).2))
    let Sz v := (patch v).translate (Z v).val
    let Cw := (firstStepFamilyPatchCovariance Sz D member).submatrix row col
    let external := firstStepFamilyPatchConvolutionVector Sz D member 1 (firstTreeWindowSite sites dW)
    let sign := initialEndpoint_orderingSign
      (initialEndpoint_windowTuple sites dW (Finset.univ.image gen))
    hmsosSampledUVPlanarProjectionPhase out y rExt X *
        (sign * prefactors.plane *
          torusFirstStepBBFCoordinateSummand a Cw (fun j => external (slot j))
            (Finset.univ.image (gen ∘ σ)) S h (fun j => gen (σ j))) =
      prefactors.torus * (factor * (contractionCovarianceProduct entry h * exterior) * residual) := by
  intro n patch words label idx colour role q e row col slot rows cols C lift entry exterior
    residual out v factor X Sz Cw external sign
  have hC : Cw = (fun i j =>
      ∑ b, selectedPatchMatrix (Sz (cols j).1) cut.cutoff.weights b (cols j).2 *
        dressedSourceFastSpatialMatrixElement fast z
          (torusFirstStepModeCoordinates ((Sz (rows i).1).white (rows i).2 -
            (Sz (cols j).1).black b))) := by
    ext i j
    change firstStepFamilyPatchCovariance Sz D member (row i) (col j) = _
    rw [firstStepFamilyPatchCovariance_apply]
    apply Finset.sum_congr rfl
    intro b _
    simp only [hw, hkernel, firstTreePatchRows, firstTreePatchWhitePosition, cols, rows]
    congr 2
    change torusFirstStepModeCoordinates (-((Sz (cols j).1).black b)) -
        torusFirstStepModeCoordinates (-((Sz (rows i).1).white (rows i).2)) = _
    rw [← map_sub, neg_sub_neg]
  have hE : external = firstTreePatchConvolutionVector Sz cut.cutoff cut.profile.toFun
      cut.cutoff.d.val 1 (firstTreeWindowSite sites dW) :=
    funext (lastMode_movingFamily_convolutionVector_eq_of_multiplier Sz D member cut hw hd hm 1
      (firstTreeWindowSite sites dW))
  have hx : firstTreeWindowOutput sites dW ∘ gen = fun j =>
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2) := funext hk
  have hv : Function.Injective v := out.symm.injective.comp ho
  have H := hmsosSampledUVSelectedPrincipalTerm_eq_absolutePlanarLift F T hT L M cut hprofile fast z hs
    y hy₀ hy₁ hy₂ p hi hsmall prefactors P hb a S h o δ sites dW gen hgen hk σ Z rExt hv
  rw [hC, hE]
  apply hmsosSampledUVPlanarProjectionPhase_mul_eq_of_signedHistory out y rExt o ho δ
  dsimp only at H ⊢
  rw [hx] at H
  simpa only [out, v, factor, entry, exterior, residual, sign, Sz, cols, rows, col, row, slot,
    role, colour, idx, words, label, patch, n, lift, C, Function.comp_apply, mul_assoc] using H

end TiltedIsing.Impl.Transfer

end
