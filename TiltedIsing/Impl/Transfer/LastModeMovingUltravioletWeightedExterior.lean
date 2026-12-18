-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedRowBudget
import Mathlib.Tactic

/-! # Weighted exterior row budgets in the output-rooted moving expansion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Spend a separate exterior reserve in the complete output chart and
in the pinned period row. The weight uses the distance to the balanced
centre of the actual external leg (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletLiftedExterior_weightedRows_le
    {T : RGTorusShape} (D : TorusFirstStepCutoff) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black = (torusEntropyPatches_cutOpenSelectedPattern T a b P).black)
    (hW : Set.range S.white = (torusEntropyPatches_cutOpenSelectedPattern T a b P).white)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (i : Fin n) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ j, S.patch i = some j → ∀ k, S.patch k = some j →
      S.black k ∈ V ∧ S.white k ∈ V)
    (c : ℝ) (hc : 0 ≤ c) (rB rW : ℝ) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hf : Summable (fun x => firstIntegrationSpatialWeight c x *
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0 x‖))
    (slot output : Bool) :
    let K := rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T a b P S hB hW)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let R := torusFirstStepModeCoordinates
    let δ (x : HexCoord) := if slot then R (S.white i - x) else firstBalanceBlackCentre S i + R x
    let g (x : HexCoord) := Real.exp (c * Real.sqrt (1 + momentumNorm ((δ x).1, (δ x).2))) *
      ‖if slot then
          if output = false then ((rW * Real.sqrt D.cutoff.d.1 : ℝ) : ℂ) *
            lastModeUltravioletPlanarExternal D y (S.white i) x else 0
        else
          if output = true then ∑ j, K j i * (-(rB / Real.sqrt D.cutoff.d.1 : ℝ) : ℂ) *
            lastModeUltravioletPlanarExternal D y x (S.black j) else 0‖
    let B := if slot then
      firstNodeWhiteExternalCost D.cutoff.weights D.profile.toFun D.cutoff.d.1 c rW
      else firstNodeBlackExternalCost S D.cutoff.weights D.profile.toFun D.cutoff.d.1 c rB i
    Summable g ∧ (∑' x, g x) ≤ Real.exp c * B ∧
      Summable (fun p : rgPeriodLattice T.basis => g p.val) ∧
      (∑' p : rgPeriodLattice T.basis, g p.val) ≤ Real.exp c * B := by
  intro K R δ g B
  have hB₀ : 0 ≤ B := by
    dsimp only [B]
    split
    · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hrW
    · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hrB _
  have hrow : Summable g ∧ (∑' x, g x) ≤ Real.exp c * B := by
    cases slot <;> cases output
    · simpa [g] using mul_nonneg (Real.exp_nonneg c) hB₀
    · have h := lastMode_ultravioletLiftedBlackRow_le T D a b P S hB hW y hy₀ hy₁ hy₂
        i 0 V hchart hmem c rB hc hrB hf
      simpa [g, δ, R, B, K] using h
    · have h := lastMode_ultravioletLiftedWhiteRow_le D y (S.white i) c rW hc hrW hf
      simpa [g, δ, R, B] using h
    · simpa [g] using mul_nonneg (Real.exp_nonneg c) hB₀
  exact ⟨hrow.1, hrow.2, hrow.1.comp_injective Subtype.val_injective,
    (tsum_comp_le_tsum_of_inj hrow.1 (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) Subtype.val_injective).trans hrow.2⟩

end TiltedIsing.Impl.Transfer
