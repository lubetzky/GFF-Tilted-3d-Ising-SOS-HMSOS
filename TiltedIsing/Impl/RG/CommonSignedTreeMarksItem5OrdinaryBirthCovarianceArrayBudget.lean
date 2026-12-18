-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryLocalActivity
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
import Mathlib.Tactic

/-! # One-sided input arrays for ordinary covariance births -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5BranchPlacementLabel (emptyChildLabelMass emptyChildLabelMass_sum_components)

/-- Summing the actual covariance-birth input array gives the ordinary
predecessor bound plus the allowed running local. Using the same cursor
on both sides and the successor slot selects the unchanged input. -/
theorem ordinaryCovarianceArray_le_of_predecessor
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j r : ℕ) (F : Item5Cutoff)
    {κ τ b M e R : ℝ} (hb : 1 ≤ b) (hM : 0 ≤ M) (he : 0 ≤ e) (hR₀ : 0 ≤ R)
    (i : Fin (r + 2)) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let c := (X.history (j + 1)).1
    let z := (X.history (j + 1)).2
    ‖1 + z‖ ≤ 2 →
    (keep [some (j + 1)] → ∃ δ : ℝ, δ ≤ 1 ∧ δ ≤ e ∧ ‖c‖ ≤ δ ∧ ‖z‖ ≤ δ) →
    Item5OrdinaryRow.mass (fun u => (X.addressRemainder (j + 1) u.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s ≤ ENNReal.ofReal R →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X (j + 1) F τ keep (i + 1) i)
        κ b s s < ⊤ ∧
    (∑' n, ∑ l, ∑ v ∈ Item5CenteredState.selection D (j + 1) [],
      emptyChildLabelMass X X j F κ τ b (M * s) keep (i + 1) i v n l) ≤
      ENNReal.ofReal (R + D.item5OrdinaryBranchLocalConstant b M * e) := by
  intro s H c z hζ hlocal hR
  let C := D.item5OrdinaryBranchLocalConstant b M
  let G := X.inheritedOrdinaryRegularRows X (j + 1) F τ keep (i + 1) i
  have hi : i ≠ i + 1 := by
    intro hi
    have h01 := add_left_cancel (show i + 0 = i + 1 by rw [add_zero, ← hi])
    have hv := congrArg Fin.val h01
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hG : Item5OrdinaryRow.mass G κ b s s ≤ ENNReal.ofReal R := by
    unfold G Item5PrimitivePrefix.inheritedOrdinaryRegularRows
    simpa only [hi, ite_false, ite_self] using hR
  refine ⟨hG.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hH : (fun u : Fin (j + 2) =>
      (if i < i + 1 then X else X).history u.val) = H := by
    funext u
    rw [ite_self]
  have hTaylor (ht : D.loc = .taylor) :
      wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s ≤ ENNReal.ofReal (C * ‖c‖) := by
    simpa only [C, c, s, H, Fin.val_last, KernelChart.item5OrdinaryBranchLocalConstant, ht] using
      D.item5TaylorOldLocal_joined_le ht H κ b hζ
  have hFinite (hD : D.loc = .taylor) : Item5OrdinaryRow.mass (fun v =>
      X.inheritedTaylorChild X (j + 1) F τ keep (i + 1) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    rw [X.inheritedTaylorChild_mass X (j + 1) F κ b τ keep (i + 1) i]
    refine ENNReal.add_lt_top.mpr ⟨hG.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    rw [hH]
    split
    · exact (hTaylor hD).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hArray := emptyChildLabelMass_sum_components X X j F κ τ b (M * s)
    (zero_lt_one.trans_le hb) keep (i + 1) i (hG.trans_lt ENNReal.ofReal_lt_top)
    hFinite
  rw [hH] at hArray
  let localMass := if D.loc = .sine then
    ∑ v ∈ Item5InputComponent.all, wickSineLabelActivity b s
      (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ (M * s) v l)
    else wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s
  have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hLoc : (if i ≠ i + 1 ∧ keep [some (j + 1)] then localMass else 0) ≤
      ENNReal.ofReal (C * e) := by
    split
    · rename_i hk
      obtain ⟨δ, hδ₁, hδe, hc, hz⟩ := hlocal hk.2
      cases hD : D.loc
      · simp only [localMass, hD, reduceCtorEq, ite_false]
        exact (hTaylor hD).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hc.trans hδe) hC))
      · simp only [localMass, hD, ite_true]
        have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        have hrad : M * s ≤ max 1 M * s :=
          mul_le_mul_of_nonneg_right (le_max_right ..) hs.le
        refine (Item5InputComponent.oldUnitLabelSlice_activity_le_of_radius D H κ b
          (M * s) (max 1 M) (zero_lt_one.trans_le hb) (mul_nonneg hM hs.le)
          (le_max_left ..) hrad).trans ?_
        apply ENNReal.ofReal_le_ofReal
        have hcost := sineLocalCost_le D b hb c z δ hδ₁
          (fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le c).trans hc))
          (fun w u => (norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ w).trans
            ((norm_fst_le c.2).trans ((norm_snd_le c).trans hc))))
          ((norm_snd_le c.2).trans ((norm_snd_le c).trans hc)) hz
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hδe hC)
        simpa only [C, c, z, H, KernelChart.z, Fin.val_last,
          KernelChart.item5OrdinaryBranchLocalConstant, hD, mul_assoc] using
          mul_le_mul_of_nonneg_left hcost (zero_le_one.trans (le_max_left 1 M))
    · exact bot_le
  have hCommute :
      (∑' n : ℕ, ∑ l : Fin (n + 2) → JetLeg, ∑ v ∈ Item5CenteredState.selection D (j + 1) [],
        emptyChildLabelMass X X j F κ τ b (M * s) keep (i + 1) i v n l) =
      ∑ v ∈ Item5CenteredState.selection D (j + 1) [], ∑' n : ℕ,
        ∑ l : Fin (n + 2) → JetLeg, emptyChildLabelMass X X j F κ τ b (M * s)
          keep (i + 1) i v n l := by
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact tsum_congr fun _ => Finset.sum_comm
  rw [hCommute, hArray]
  rw [ENNReal.ofReal_add hR₀ (mul_nonneg hC he)]
  exact add_le_add hG hLoc

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
