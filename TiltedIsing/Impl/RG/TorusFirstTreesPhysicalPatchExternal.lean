-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepExternalFourierInversion
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchGram
import TiltedIsing.Impl.RG.TorusFirstTreesFatInteriorKernel
import Mathlib.Tactic

/-! # The selected columns of the actual slow external profile -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers

/-- The selected black column of the actual external convolution is,
in modulus, the twisted image sum of the full planar selected column.
Both the exceptional restricted stencil and the identity complement
use their assigned spatial centres. -/
theorem torusFirstTrees_actualExternalColumn_norm_eq
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (j : Fin n) (z : HexCoord) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ p, S.patch j = some p → ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) :
    let Γ := torusFirstStepModePeriodLattice T
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter y
    let θ := (τ⁻¹).compAddMonoidHom Γ.subtype
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    ‖∑ i, K i j * torusFirstStepActualExternalQuotientValue (T := T) D y 0
      ((R (z - S.black i) : HexCoord) : HexCoord ⧸ Γ)‖ =
    ‖firstStepTwistedImageSum Γ θ
      (firstBalanceBlackKernel S D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j)
      (firstBalanceBlackCentre S j - R (-z))‖ := by
  classical
  intro Γ R τ θ ST K
  let F := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0
  let f (x : HexCoord) := firstStepTwistedImageSum Γ θ F (R x - R (-z))
  let q (i : Fin n) := torusFirstStepActualExternalQuotientValue (T := T) D y 0
    ((R (z - S.black i) : HexCoord) : HexCoord ⧸ Γ)
  have hθ (γ : Γ) : ‖θ γ‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
  obtain ⟨_, a₀, ha₀, hext⟩ := torusFirstStepPlanarKernelWeightedSummability D.cutoff.weights D.cutoff
    D.profile rfl D.insideFourierBoundary D.radius_le_half
  have hF : Summable fun x => ‖F x‖ :=
    (hext 0).of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha₀.le (Real.sqrt_nonneg _)))
  have hf (i : Fin n) : q i = (τ (R z))⁻¹ * (τ (R (S.black i)) * f (-S.black i)) := by
    have h := torusFirstStep_actualExternal_eq_localImageSum (T := T) D y 0 (R (z - S.black i))
    change τ (R (z - S.black i)) * q i = firstStepTwistedImageSum Γ θ F (R (z - S.black i)) at h
    have he : R (-S.black i) - R (-z) = R (z - S.black i) := by
      rw [map_sub, map_neg, map_neg, neg_sub_neg]
    have hτ (x : HexCoord) : τ (R x) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
    unfold f
    rw [he, ← h, map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    field_simp [hτ]
  have hsum :
      (∑ i, K i j * q i) = (τ (R z))⁻¹ * (∑ i, K i j * (τ (R (S.black i)) * f (-S.black i))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf]
    ring
  have hplanar :
      (∑ i, selectedPatchMatrix S D.cutoff.weights i j * f (-S.black i)) =
        firstStepTwistedImageSum Γ θ
          (firstBalanceBlackKernel S D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j)
          (firstBalanceBlackCentre S j - R (-z)) := by
    have h := torusFirstTrees_fatExternalColumn_imageSum S j Γ θ hθ D.cutoff.weights
      D.profile.toFun (2 * D.cutoff.d.1) hF (firstBalanceBlackCentre S j - R (-z))
    rw [sub_sub_cancel] at h
    exact h
  change ‖∑ i, K i j * q i‖ = _
  rw [hsum, norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one, one_mul, ← hplanar]
  cases hj : S.patch j with
  | none =>
      have hST : ST.patch j = none := hj
      rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
      · simp only [K, rgTorusPatchMatrix, selectedPatchMatrix, hj, hST, ite_true, one_mul,
          norm_mul, torusFirstStepOrientationCharacter_norm]
        have hτ : ‖τ (R (S.black j))‖ = 1 := torusFirstStepOrientationCharacter_norm y _
        rw [hτ, one_mul]
      · intro i _ hi
        by_cases hi' : S.patch i = none
        · simp [selectedPatchMatrix, hi', hi]
        · simp [selectedPatchMatrix, hj, hi', Ne.symm hi']
      · simp
      · intro i _ hi
        by_cases hi' : ST.patch i = none
        · simp [K, rgTorusPatchMatrix, hi', hi]
        · simp [K, rgTorusPatchMatrix, hST, hi', Ne.symm hi']
      · simp
  | some p =>
      have hc := torusFirstTrees_fatPatchColumn_chartGauge T a b P S hB hW
        D.cutoff.weights y hy0 hy1 hy2 j p hj V hchart (hmem p hj) f
      simp only [torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2] at hc
      change (∑ i, K i j * (τ (R (S.black i)) * f (-S.black i))) = _ at hc
      have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
        unfold torusFirstStepModeGauge
        simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
      rw [hc]
      simp only [norm_mul, norm_inv, hg, inv_one, torusFirstStepOrientationCharacter_norm, one_mul]
      rfl

end TiltedIsing.Impl.RG
