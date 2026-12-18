-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveGroupWeight
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionTailAssembly
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionCountability
import Mathlib.Tactic

/-! # Summing over the complete groups at one thin pattern

Reserve half of the shifted energy for the
positive budget while holding the original group and thin test fixed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

variable {C₀ : ℕ} {n Θ₁ Θ₂ : ℕ+}

/-- All actual histories containing a thin group with the specified pattern. -/
def interfacePrimitiveThinAtPattern (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    Set (InterfaceHistoryOf M) :=
  {X | ∃ G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X,
    mixedFamilyPattern (interfaceWitnessEnlargement U β M) G = P ∧
    interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
      (interfaceWitnessEnlargement U β M) G}

/-- Sum the specified-group probability over every full thin state at a
fixed reference pattern. The exponent is uniform over the tori and tilings. -/
theorem interfacePrimitiveThinAtPattern_le (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
        (P : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 →
        interfaceCompleteHistoryMeasure U β hn M (interfacePrimitiveThinAtPattern U β M P) ≤
          ENNReal.ofReal (Real.exp (-(1 / 32 : ℝ) * β ^ (2 / 5 : ℝ) * P.card)) := by
  obtain ⟨C, t₀, _, hbudget⟩ := interfacePerturbedThinGroupActivity_le
  obtain ⟨β₀, hnorm⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  let ε := fun β => U.normC * Real.exp (-U.normc * β)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop U.normc_pos)
    simpa only [ε, Function.comp_def, id_eq, neg_mul, mul_zero] using h.const_mul U.normC
  have hεsmall : ∀ᶠ β : ℝ in atTop, ε β < 1 / 2 :=
    hε.eventually (eventually_lt_nhds (by norm_num))
  have ht : Tendsto (fun β => (β - ε β) / 2) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (2 * a + 1), hεsmall] with β hβ hεβ
    linarith
  have hη : Tendsto (fun β => interfacePositiveBudgetRate C ((β - ε β) / 2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_div_const (by norm_num : 0 < (64 : ℝ)))
    simpa only [interfacePositiveBudgetRate, Function.comp_def, neg_div, mul_zero]
      using h.const_mul C
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop β₀,
    eventually_ge_atTop U.threshold, hεsmall, ht.eventually_ge_atTop t₀,
    hη.eventually (eventually_lt_nhds zero_lt_one),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop 96]
    with β hβ hnormβ hU hεβ ht₀ hηβ hlarge
  intro n Θ₁ Θ₂ hn M P hP
  let enl := interfaceWitnessEnlargement U β M
  let thin := interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β) enl
  let Groups := InterfacePerturbedGeometricGroupsAtPattern enl P thin
  let occurs : Groups → Set (InterfaceHistoryOf M) := fun G =>
    {X | G.1 ∈ interfaceHistoryGroups enl X}
  have hcover : interfacePrimitiveThinAtPattern U β M P ⊆ ⋃ G, occurs G := by
    rintro X ⟨G, hGX, hGP, hGt⟩
    let S := interfaceBudgetDecomposeCollection
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M))
      X (interfacePositiveBudget_historyFootprintsInReference X)
    let G' : Groups := ⟨G, ⟨S, hGX⟩, hGP, hGt⟩
    exact Set.mem_iUnion.mpr ⟨G', hGX⟩
  have hnorm' := hnorm β hnormβ (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M) hn M.1 M.2
  have hoccurs (G : Groups) : interfaceCompleteHistoryMeasure U β hn M (occurs G) ≤
      interfacePerturbedGroupActivity (β - ε β) (4 * ε β) P G.1 := by
    have hG := interfaceSpecifiedGroupProbability_le_of_delete U β hn M hU G.1
      hnorm'.1 hnorm'.2.1
    have heq := congrArg (fun Q : Finset (InterfaceFaceOf n Θ₁ Θ₂) =>
      interfacePerturbedGroupActivity (β - ε β) (4 * ε β) Q G.1) G.2.2.1
    exact hG.trans_eq heq
  letI : Countable (InterfaceAtomOf M) :=
    interfacePerturbedAtom_countable (hφ := sosPhysicalImageReference_monotone M)
  haveI : Countable Groups := inferInstanceAs
    (Countable (InterfacePerturbedGeometricGroupsAtPattern enl P thin))
  refine ((measure_mono hcover).trans
    ((measure_iUnion_le occurs).trans (ENNReal.tsum_le_tsum hoccurs))).trans ?_
  have hB : 0 < interfaceHistoryBudget β := interfaceHistoryBudget_pos (by linarith)
  let d := historyThinThreshold β / interfaceHistoryBudget β
  have hfloor (G : Groups) : d * P.card ≤ interfacePerturbedGroupEnergy G.1 := by
    obtain ⟨⟨S, hG⟩, hGP, hGt⟩ := G.2
    simpa only [hGP] using interfacePerturbedGeometricThinEnergyFloor β _ hB enl
      S.1 G.1 hG hGt
  have hbound := hbudget (β - ε β) (by linarith) ht₀ enl
    (interfaceWitnessEnlargement_cover U β M) (4 * ε β) d P thin hP hfloor
  refine hbound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hrate := interfacePerturbedThinRate_le_of_bounded_charges β (2 * ε β)
    (interfacePositiveBudgetRate C ((β - ε β) / 2)) hβ (by linarith) hηβ.le hlarge
  have hd : 0 ≤ d := div_nonneg (Real.rpow_nonneg (by linarith) _) hB.le
  have hεpos : 0 ≤ ε β := mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
  have hshift := mul_le_mul_of_nonneg_right
    (show (β - 2 * ε β) / 2 ≤ (β - ε β) / 2 by linarith) hd
  change 2 * (2 * ε β) - ((β - 2 * ε β) / 2) * d +
    interfacePositiveBudgetRate C ((β - ε β) / 2) ≤ _ at hrate
  exact mul_le_mul_of_nonneg_right (by linarith only [hrate, hshift]) (Nat.cast_nonneg _)

end TiltedIsing.Impl.Transfer
end
