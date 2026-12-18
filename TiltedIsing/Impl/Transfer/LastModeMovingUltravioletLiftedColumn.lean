-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedExternal
import TiltedIsing.Impl.RG.TorusFirstTreesFatInteriorKernel
import Mathlib.Tactic

/-! # The balanced external stencil at the actual output lift -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped BigOperators Classical

/-- At each output lift, the transformed black field has the norm of
the ordinary planar balanced column at its actual lifted displacement.
The same input period applies to every entry of the stencil, allowing
its cancellation before the image norm is taken (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletLiftedBlackColumn_norm_eq
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black = (torusEntropyPatches_cutOpenSelectedPattern T a b P).black)
    (hW : Set.range S.white = (torusEntropyPatches_cutOpenSelectedPattern T a b P).white)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (i : Fin n) (x : HexCoord) (p : rgPeriodLattice T.basis) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ j, S.patch i = some j → ∀ k, S.patch k = some j →
      S.black k ∈ V ∧ S.white k ∈ V) :
    let w := D.cutoff.weights
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let R := torusFirstStepModeCoordinates
    let z := firstBalanceBlackCentre S i + R (x - p.val)
    ‖∑ k, K k i * lastModeUltravioletPlanarExternal D y x (S.black k + p.val)‖ =
      ‖firstBalanceBlackKernel S w D.profile.toFun (2 * D.cutoff.d.1) i z‖ := by
  intro w ST K R z
  let τ := torusFirstStepOrientationCharacter y
  let F := firstIntegrationExternalKernel w D.profile.toFun (2 * D.cutoff.d.1) 0
  let f (u : HexCoord) := F (R u + R (x - p.val))
  let phase := (τ (R x))⁻¹ * τ (R p.val)
  have hτ (u : HexCoord) : ‖τ u‖ = 1 := torusFirstStepOrientationCharacter_norm y u
  have hfactor : (∑ k, K k i * lastModeUltravioletPlanarExternal D y x (S.black k + p.val)) =
      phase * ∑ k, K k i * (τ (R (S.black k)) * f (-S.black k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have harg : R (x - (S.black k + p.val)) = R (-S.black k) + R (x - p.val) := by
      rw [← map_add]
      congr 1
      abel
    change K k i * ((τ (R x))⁻¹ * τ (R (S.black k + p.val)) *
      F (R (x - (S.black k + p.val)))) = _
    rw [harg, map_add R, AddChar.map_add_eq_mul]
    unfold phase f
    ring
  have hkernel : firstBalanceBlackKernel S w D.profile.toFun (2 * D.cutoff.d.1) i z =
      ∑ k, selectedPatchMatrix S w k i * f (-S.black k) := by
    unfold firstBalanceBlackKernel
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (selectedPatchMatrix S w k i * ·)
    apply congrArg F
    change R (-S.black k) - (firstBalanceBlackCentre S i - z) = _
    dsimp only [z]
    abel
  rw [hfactor, hkernel, norm_mul]
  have hphase : ‖phase‖ = 1 := by simp [phase, norm_inv, hτ]
  rw [hphase, one_mul]
  cases hi : S.patch i with
  | none =>
    have hST : ST.patch i = none := hi
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp [K, rgTorusPatchMatrix, selectedPatchMatrix, hi, hST, hτ]
    · intro k _ hk
      by_cases h : S.patch k = none
      · simp [selectedPatchMatrix, h, hk]
      · simp [selectedPatchMatrix, hi, h, Ne.symm h]
    · simp
    · intro k _ hk
      by_cases h : ST.patch k = none
      · simp [K, rgTorusPatchMatrix, h, hk]
      · simp [K, rgTorusPatchMatrix, hST, h, Ne.symm h]
    · simp
  | some j =>
    have h := torusFirstTrees_fatPatchColumn_chartGauge T a b P S hB hW
      w y hy₀ hy₁ hy₂ i j hi V hchart (hmem j hi) f
    simp only [torusFirstTrees_localGauge_eq_orientationCharacter y hy₀ hy₁ hy₂] at h
    change (∑ k, K k i * (τ (R (S.black k)) * f (-S.black k))) = _ at h
    have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
      unfold torusFirstStepModeGauge
      simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
    rw [h]
    simp only [norm_mul, norm_inv, hg, torusFirstStepOrientationCharacter_norm,
      inv_one, one_mul, rgLiquidWeights_swapAC]

end TiltedIsing.Impl.Transfer
