-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionGroupActivities
public import TiltedIsing.Impl.Sos.HistoryScales
import TiltedIsing.Impl.Interface.ProjectionQuotientArea
import TiltedIsing.Impl.Interface.HistoryContactVariation

/-! # The geometric high-cost mass test on complete interface groups -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- An isolated atom has nonnegative energy by signed flux relative to the
monotone reference. This applies to every full three-stage state, including
winding states. -/
theorem interfacePerturbedAtomEnergy_nonneg (g : Atom) :
    0 ≤ interfaceProposedGroupEnergy g := by
  rw [interfaceBudgetGroupEnergy_eq_historyExcess]
  have h := interfaceQuotientAreaDifference_eq_twice_negative g.history.periodicInterface φ
    (periodicReference_monotone3 φ hφ)
  have hz : 0 ≤ (TiltedIsing.isingEnergy n g.history.interface : ℤ) -
      TiltedIsing.isingEnergy n φ.1 := by
    change 0 ≤ (TiltedIsing.isingEnergy n g.history.periodicInterface.1 : ℤ) -
      TiltedIsing.isingEnergy n φ.1
    rw [h]
    positivity
  unfold CompleteInterfaceHistory.excess
  exact_mod_cast hz

/-- The source high-cost decision on an expanded component (§4 [`sec:model-grassmann`]).
The mass uses the expanded footprint before six-class enlargement. -/
def interfacePerturbedExpandedComponentHighCost (B : ℝ) (D : Finset Atom) : Prop :=
  (mixedFamilyPattern interfacePerturbedExpandedPattern D).card ≤
    B * ∑ g ∈ D, interfaceProposedGroupEnergy g

/-- High-cost mass in the geometric group, before contact marks. Each
expanded component contributes its own size. -/
def interfacePerturbedHighCostMass (B : ℝ) (G : Finset (Finset Atom)) : ℝ :=
  ∑ D ∈ G, if interfacePerturbedExpandedComponentHighCost B D then
    ((mixedFamilyPattern interfacePerturbedExpandedPattern D).card : ℝ) else 0

/-- The thin label for a regrouped geometric group at the original geometric
temperature (§4 [`sec:model-grassmann`]). -/
def interfacePerturbedGeometricGroupIsThin (β B : ℝ) (enlarge : Finset Atom → Finset Face)
    (G : Finset (Finset Atom)) : Prop :=
  historyThinThreshold β * (mixedFamilyPattern enlarge G).card ≤
    interfacePerturbedHighCostMass B G

/-- The thin label forces the exact energy floor needed by the reserved
half-temperature estimate. Each atom is counted only in its own expanded
component. -/
theorem interfacePerturbedGeometricThinEnergyFloor
    (β B : ℝ) (hB : 0 < B) (enlarge : Finset Atom → Finset Face)
    (S : Finset Atom) (G : Finset (Finset Atom))
    (hG : G ∈ interfacePerturbedRegroupedComponents S enlarge)
    (hthin : interfacePerturbedGeometricGroupIsThin β B enlarge G) :
    historyThinThreshold β / B * (mixedFamilyPattern enlarge G).card ≤
      interfacePerturbedGroupEnergy G := by
  have hpart := mixedComponents_isOverlapPartition interfacePerturbedExpandedPattern
    (G.biUnion id)
  change IsOverlapPartition interfacePerturbedExpandedPattern (G.biUnion id)
    (interfacePerturbedExpandedComponents (G.biUnion id)) at hpart
  rw [interfacePerturbedRegroupedComponents_recover S enlarge G hG] at hpart
  have hdisj : (G : Set (Finset Atom)).PairwiseDisjoint id := by
    intro D hD E hE hDE
    apply Finset.disjoint_left.mpr
    exact fun g hg hg' => (hpart.2.2 hD hE hDE g hg g hg').1 rfl
  have henergy : interfacePerturbedGroupEnergy G =
      ∑ D ∈ G, ∑ g ∈ D, interfaceProposedGroupEnergy g := by
    unfold interfacePerturbedGroupEnergy
    exact Finset.sum_biUnion hdisj
  have hmass : interfacePerturbedHighCostMass B G ≤
      ∑ D ∈ G, B * ∑ g ∈ D, interfaceProposedGroupEnergy g := by
    unfold interfacePerturbedHighCostMass
    apply Finset.sum_le_sum
    intro D hD
    split_ifs with hd
    · exact hd
    · exact mul_nonneg hB.le (Finset.sum_nonneg fun g _ => interfacePerturbedAtomEnergy_nonneg g)
  rw [← Finset.mul_sum, ← henergy] at hmass
  rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm _ B]
  exact (show _ ≤ interfacePerturbedHighCostMass B G from hthin).trans hmass

end
end TiltedIsing.Impl.Interface
