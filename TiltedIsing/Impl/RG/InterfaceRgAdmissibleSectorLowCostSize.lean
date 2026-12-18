-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorConnectedWindows
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCarriedConnectivity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBlockCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost

/-! # The doubled budget is a lower size bound on low-cost auxiliary groups -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "D" => auxiliaryNormalizedGasData U s 0

private theorem auxiliaryNormalizedBlock_one_le_excess
    (h₃ : AuxiliarySectorVerticalActive S₀) (B : AuxiliaryNormalizedBlock S₀) :
    1 ≤ B.val.history.excess := by
  let X := B.val
  have hUniv : (Finset.univ : Finset (AuxiliaryHistoryBaseComponent X)) ∈
      auxiliaryHistoryExpandedComponents X := B.property.symm ▸ Finset.mem_singleton_self _
  obtain ⟨C, _⟩ := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.1 _ hUniv).1
  obtain ⟨_, q, hq, _⟩ := (auxiliaryOldBaseFootprint_quotientConnected X h₃ C).nonempty
  obtain ⟨I, W, hW, hcover, hI, _⟩ := auxiliaryNormalizedBlock_shortIncidenceRemainder U s h₃ B 2
  have hmem : cylOrientedFace (auxiliaryPeriodMap S₀) q ∈ W := by
    apply Finset.mem_coe.mp
    rw [hW]
    exact Set.mem_iUnion.mpr ⟨C, Set.mem_image_of_mem _ hq⟩
  rw [hcover] at hmem
  obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp hmem
  have hIpos : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hEpos : 0 < X.history.excess := by linarith
  change 1 ≤ X.history.excess
  unfold CylCompleteHistory.excess at hEpos ⊢
  have hi' : (cylEnergy (auxiliaryPeriodMap S₀) X.history.interface : ℤ) -
      (cylEnergy (auxiliaryPeriodMap S₀) (auxiliaryReference S₀) : ℤ) > 0 := by
    exact_mod_cast hEpos
  have h : 1 ≤ (cylEnergy (auxiliaryPeriodMap S₀) X.history.interface : ℤ) -
      (cylEnergy (auxiliaryPeriodMap S₀) (auxiliaryReference S₀) : ℤ) := by omega
  exact_mod_cast h

private theorem auxiliaryGasObjectCost_one_le
    (h₃ : AuxiliarySectorVerticalActive S₀) (o : (D).Obj) :
    1 ≤ auxiliaryGasObjectCost U s o := by
  rcases o with B | ⟨m | x, d⟩
  · exact auxiliaryNormalizedBlock_one_le_excess U s h₃ B
  · change (1 : ℝ) ≤ (U.family.mass (some s) m.1 : ℝ)
    exact_mod_cast U.family.mass_pos (some s) m.1
  · change (1 : ℝ) ≤ (U.family.mass (some s) x : ℝ)
    exact_mod_cast U.family.mass_pos (some s) x

/-- Every actual nonempty auxiliary marked group pays at least one unit
of retained history excess or mark mass (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasGroup_cost_one_le (h₃ : AuxiliarySectorVerticalActive S₀)
    (g : (D).Config) (hg : IsGroup (D).ov g) :
    1 ≤ auxiliaryGasCost U s g := by
  obtain ⟨o, ho⟩ := Finsupp.support_nonempty_iff.mpr hg.1
  have hmult : (1 : ℝ) ≤ g o := by
    exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ho)
  have hone : (1 : ℝ) ≤ (g o : ℝ) * auxiliaryGasObjectCost U s o := by
    simpa only [one_mul] using mul_le_mul hmult (auxiliaryGasObjectCost_one_le U s h₃ o)
      (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg _)
  exact hone.trans (Finset.single_le_sum
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1).trans
      (auxiliaryGasObjectCost_one_le U s h₃ j))) ho)

/-- A low-cost auxiliary group's enlarged window is larger than the
doubled interface witness budget (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasEnlargedWindow_size_of_lowCost (h₃ : AuxiliarySectorVerticalActive S₀)
    (β : ℝ) (hβ : 0 < β) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (D).Config) (hg : IsGroup (D).ov g)
    (hlow : interfaceHistoryBudget β * auxiliaryGasCost U s g < ((D).pattern g).card) :
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    interfaceHistoryBudget β < (Q g).card := by
  intro Q
  have hsub : (D).pattern g ⊆ Q g :=
    (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1 g |>.1
  have hle : interfaceHistoryBudget β ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (auxiliaryGasGroup_cost_one_le U s h₃ g hg) (interfaceHistoryBudget_pos hβ).le
  exact (hle.trans_lt hlow).trans_le (by exact_mod_cast Finset.card_le_card hsub)

end
end TiltedIsing.Impl.RG
