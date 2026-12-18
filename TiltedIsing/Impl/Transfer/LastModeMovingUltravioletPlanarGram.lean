-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletColumn
public import TiltedIsing.Impl.RG.FirstStepFamilyContractions
import TiltedIsing.Impl.RG.FirstIntegrationAnchoredFatGain
import Mathlib.Tactic

/-! # Planar Gram vectors on the actual moving ultraviolet lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped Classical InnerProductSpace

/-- The principal selected moving covariance on a regular lift has the
planar Gram bounds slot by slot, including the improved interior bound.
The period phase is a product of two endpoint phases and so preserves
both vector norms. The matching of the planar family kernel to the
moving fast covariance is the one supplied by the moving first integration
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPrincipal_gram_of_familyKernel
    {V : Type*} [Fintype V] {T : RGTorusShape} {n t : V → ℕ}
    (P : V → RGTorusPattern T) (u v : V → ℝ)
    (patch : ∀ i, SelectedPatchSupport (n i) (t i))
    (hB : ∀ i, Set.range (patch i).black = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).black)
    (hW : ∀ i, Set.range (patch i).white = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).white)
    (chart : (i : V) → Fin (n i) → Finset HexCoord)
    (hchart : ∀ i j, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((chart i j : Set HexCoord) ∪ ((chart i j).biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ i j h, (patch i).patch j = some h →
      ∀ l, (patch i).patch l = some h → (patch i).black l ∈ chart i j ∧ (patch i).white l ∈ chart i j)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (a : ι)
    (hkernel : ∀ x, D.covariance.kernel a x = dressedSourceFastSpatialMatrixElement F z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (Z : V → rgPeriodLattice T.basis) (c : ℝ) (hc : 0 < c) :
    let ST i := torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T D.weights y)
    ∃ W B : (Σ i, Fin (n i)) → CorrectGramSpace,
      (∀ i j, (∑ l, K j.1 l j.2 * lastMode_movingFastPairImage T F z y
        ((patch j.1).black l + (Z j.1).val) ((patch i.1).white i.2 + (Z i.1).val) 0) =
        ⟪W i, B j⟫_ℂ) ∧
      (∀ i, ‖W i‖ ≤ Real.sqrt (1 + c ^ 2)) ∧
      (∀ j, ‖B j‖ ≤ if (patch j.1).IsWhiteInterior j.2 then 1 else (3 * C.ordinaryMass) / c) := by
  intro ST K
  obtain ⟨W₀, B₀, hGram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights c hc a
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let x (i : Σ i, Fin (n i)) := (patch i.1).white i.2
  let L (i : V) := (patch i).translate (Z i).val
  let phaseW (i : Σ i, Fin (n i)) := (τ (R (x i)))⁻¹ * (τ (R (Z i.1).val))⁻¹
  let phaseB (j : Σ i, Fin (n i)) :=
    witnessMovingPhysicalColumnPhase y (patch j.1) j.2 * τ (R (Z j.1).val)
  let posW (i : Σ i, Fin (n i)) := selectedPatchFourierCoord (-(x i + (Z i.1).val))
  let formB (j : Σ i, Fin (n i)) := firstNodePatchForm (L j.1) D.weights j.2
  have hphaseW i : ‖phaseW i‖ = 1 := by
    simp [phaseW, τ, norm_inv, torusFirstStepOrientationCharacter_norm]
  have hphaseB j : ‖phaseB j‖ = 1 := by
    simp [phaseB, τ, witnessMoving_physicalColumnPhase_norm,
      torusFirstStepOrientationCharacter_norm]
  refine ⟨fun i => (starRingEnd ℂ (phaseW i)) • W₀ (posW i),
    fun j => phaseB j • B₀ (formB j), ?_, ?_, ?_⟩
  · intro i j
    let γ := torusFirstStep_periodModeEquiv T (Z i.1 - Z j.1)
    have hγ : γ.val = R ((Z i.1).val - (Z j.1).val) := rfl
    have hsum : (∑ l, K j.1 l j.2 * lastMode_movingFastPairImage T F z y
        ((patch j.1).black l + (Z j.1).val) (x i + (Z i.1).val) 0) =
        ∑ l, K j.1 l j.2 * lastMode_movingFastPairImage T F z y ((patch j.1).black l) (x i) γ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [lastMode_movingFastPairImage_eq_principal_at_lifts]
    have hf : firstStepFamilyBlackKernel (patch j.1) D.weights (dressedSourceFastSpatialMatrixElement F z)
        j.2 (firstBalanceBlackCentre (patch j.1) j.2 - R (-x i) + γ.val) =
        firstStepFamilyCovariance D.covariance D.weights a (formB j) (posW i) := by
      rw [show formB j = firstNodePatchForm (L j.1) D.weights j.2 from rfl,
        firstStepFamilyPatchForm_covariance, firstStepFamilyBlackKernel,
        show L j.1 = (patch j.1).translate (Z j.1).val from rfl, selectedPatchMatrix_translate]
      apply Finset.sum_congr rfl
      intro l _
      rw [hkernel]
      apply congrArg (selectedPatchMatrix (patch j.1) D.weights l j.2 * ·)
      apply congrArg (dressedSourceFastSpatialMatrixElement F z)
      change R (-(patch j.1).black l) - (firstBalanceBlackCentre (patch j.1) j.2 -
          (firstBalanceBlackCentre (patch j.1) j.2 - R (-x i) + γ.val)) =
        R (-((patch j.1).black l + (Z j.1).val)) - R (-(x i + (Z i.1).val))
      rw [hγ]
      simp only [map_sub, map_neg, map_add]
      abel
    have hcol := lastMode_movingSelectedColumnImage_eq_planarKernel T (u j.1) (v j.1) (P j.1)
      (patch j.1) (hB j.1) (hW j.1) D.weights y hy₀ hy₁ hy₂ j.2 (x i)
      (chart j.1 j.2) (hchart j.1 j.2) (hmem j.1 j.2) F z γ
    change (∑ l, K j.1 l j.2 * lastMode_movingFastPairImage T F z y ((patch j.1).black l) (x i) γ) =
      ((τ (R (x i)))⁻¹ * witnessMovingPhysicalColumnPhase y (patch j.1) j.2) *
        (τ⁻¹ γ.val * firstStepFamilyBlackKernel (patch j.1) D.weights
          (dressedSourceFastSpatialMatrixElement F z) j.2
          (firstBalanceBlackCentre (patch j.1) j.2 - R (-x i) + γ.val)) at hcol
    rw [hsum, hcol, hf, hGram.1, inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    simp only [phaseW, phaseB, hγ, AddChar.inv_apply]
    rw [map_sub R, neg_sub, sub_eq_add_neg (R (Z j.1).val),
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    ring
  · intro i
    simpa only [norm_smul, Complex.norm_conj, hphaseW, one_mul] using hGram.2.1 (posW i)
  · intro j
    have hi : (L j.1).IsWhiteInterior j.2 ↔ (patch j.1).IsWhiteInterior j.2 := by
      rw [SelectedPatchSupport.IsWhiteInterior, SelectedPatchSupport.IsWhiteInterior,
        show (L j.1).dual = (patch j.1).dual.translate (-(Z j.1).val) from
          firstIntegrationSupport_dual_translate _ _, selectedPatch_isInterior_translate]
    simpa only [norm_smul, hphaseB, one_mul, hi] using
      firstStepFamily_patchGram D a c W₀ B₀ hGram (L j.1) j.2

end TiltedIsing.Impl.Transfer
