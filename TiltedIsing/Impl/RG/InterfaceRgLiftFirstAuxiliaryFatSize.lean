-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowCostSize
import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation

/-! # Minimum size of an actual revised fat final group -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)

local notation "S₀" => U.sectorEquiv s
local notation "D" => auxiliaryLiftFirstNormalizedGasData U s t

/-- The raw patterns of the actual compatible groups pay for their total
size inside the enlarged union, even when their enlarged windows overlap. -/
theorem auxiliaryLiftFirstGasFamily_rawMass_le_enlargedCard
    (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (F : Finset (D).Config) (hF : ValidFamily (D).ov F) :
    let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR
    ∑ g ∈ F, ((D).pattern g).card ≤ (mixedFamilyPattern Q F).card := by
  intro Q
  have hQ := fun g => (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec
  have hdis : (F : Set (D).Config).PairwiseDisjoint (D).pattern := by
    intro a ha b hb hab
    exact pattern_disjoint_of_separated D (hF.2 a ha b hb hab)
  rw [← Finset.card_biUnion hdis]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨g, hg, hq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨g, hg, (hQ g).1 hq⟩

/-- An actual regrouped fat term contains a low-cost base group. Its
enlarged union therefore exceeds the doubled budget (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstGasFatFamily_size_and_lowCost
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (hβ : 1 < β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (F : Finset (D).Config) (hF : ValidFamily (D).ov F) :
    let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR
    let P := mixedFamilyPattern Q F
    let high := F.filter (fun g => (((D).pattern g).card : ℝ) ≤
      interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g)
    (∑ g ∈ high, (((D).pattern g).card : ℝ)) < β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) →
    ∃ g ∈ F, interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g < ((D).pattern g).card ∧
      interfaceHistoryBudget β < (P.card : ℝ) := by
  intro Q P high hfat
  have hQ := fun g => (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec
  have hlow : ∃ g ∈ F, interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g < ((D).pattern g).card := by
    by_contra! hn
    have hhigh : high = F := Finset.filter_eq_self.mpr hn
    have hP : P = mixedFamilyPattern (D).pattern F := by
      unfold P mixedFamilyPattern
      apply Finset.biUnion_congr rfl
      intro g hg
      exact (hQ g).2.2.1 (hn g hg)
    have hle : (P.card : ℝ) ≤ ∑ g ∈ high, (((D).pattern g).card : ℝ) := by
      rw [hP, hhigh]
      exact_mod_cast (Finset.card_biUnion_le (s := F) (t := (D).pattern))
    have hd : β ^ (-(1 / 10 : ℝ)) ≤ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg hβ (by norm_num)).le
    nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  obtain ⟨g, hg, hlow⟩ := hlow
  have hsize : interfaceHistoryBudget β < ((Q g).card : ℝ) :=
    auxiliaryLiftFirstEnlargedWindow_size_of_lowCost U s h₃ t β (by linarith) L hL R hR g (hF.1 g hg) hlow
  exact ⟨g, hg, hlow, hsize.trans_le (by
    exact_mod_cast Finset.card_le_card (Finset.subset_biUnion_of_mem Q hg))⟩

end
end TiltedIsing.Impl.RG
