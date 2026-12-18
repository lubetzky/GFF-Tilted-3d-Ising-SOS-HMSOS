-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveReindex
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveHistories

/-! # Identification of the marked gas with the positive primitive completion -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- Complete histories and the unbounded positive-budget fiber have the same carrier. -/
def interfaceHistoryPositiveFiberEquiv : InterfaceHistoryOf M ≃
    InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) where
  toFun X := ⟨X, interfacePositiveBudget_historyFootprintsInReference X⟩
  invFun X := X.1
  left_inv _ := rfl
  right_inv X := Subtype.ext rfl

/-- The corrected gas has the positive primitive completion as its partition function,
at all sufficiently large weight temperatures (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem interfaceMarkedGas_primitiveIdentity :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, InterfaceMarkedGasPrimitiveIdentity U hn M β t := by
  obtain ⟨t₀, hsum⟩ := interfaceMarkedGas_sum_exp U hn M
  refine ⟨max t₀ (max U.threshold (4 * (C₀ : ℝ) * Real.log 3)), ?_⟩
  intro t ht β
  let G := interfaceMarkedGasData U hn M β t
  have ht₀ : t ≥ t₀ := le_trans (le_max_left _ _) ht
  have htU : U.threshold ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  have ht4 : 4 * (C₀ : ℝ) * Real.log 3 ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  obtain ⟨hs, heq⟩ := hsum t ht₀ β
  let F : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} → ℝ := fun 𝒳 =>
    (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m)
  have hF (𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳}) :
      F 𝒳 = Real.exp (-t * (interfaceGasFamilyHistory M ⟨𝒳.1, 𝒳.2⟩).excess +
        (interfaceContactFunctional U.family t (interfacePhysicalContactWorld U hn M.1)).U
          (interfacePhysicalContactFaces U hn M.1 M.2
            (interfaceGasFamilyHistory M ⟨𝒳.1, 𝒳.2⟩).periodicInterface)) := by
    have hm := (interfaceMarkedGas_allowed_summable U hn M β t htU ht4 𝒳.1 𝒳.2).of_abs
    rw [interfaceGasFamilyHistory_excess, interfaceGasFamilyHistory_contactFaces]
    change (∏ B ∈ 𝒳.1, Real.exp (-t * interfaceExpandedComponentExcess M B.1)) *
      Real.exp (∑' m, G.allowedWeight 𝒳.1 m) = _
    rw [interfaceMarkedGas_allowed_sum U hn M β t 𝒳.1 hm, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.mul_sum]
    rfl
  unfold InterfaceMarkedGasPrimitiveIdentity
  rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun 𝒳 => by change 0 ≤ F 𝒳; rw [hF]; exact (Real.exp_pos _).le) hs]
  unfold interfaceInputPositivePrimitiveCompletion
  let e : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} ≃
      InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
    (interfaceGasFamilyHistoryEquiv M).trans (interfaceHistoryPositiveFiberEquiv M)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro 𝒳
  change ENNReal.ofReal (F 𝒳) = _
  rw [hF]
  rfl

end
end TiltedIsing.Impl.Interface

/-!
## Statement

`interfaceMarkedGas_primitiveIdentity U hn M :
  ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, InterfaceMarkedGasPrimitiveIdentity U hn M β t`.

* Source: Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; the perturbation's norm bounds provide
  the sufficiently large temperature threshold `t₀`.
* `U`, `hn`, and `M` specify the admissible perturbation and physical matching sector;
  `β` specifies the enlargement geometry and `t` the weight temperature.
* The conclusion unfolds to equality of the gas sum and the positive primitive completion.
  The proof sums allowed marks absolutely, reindexes compatible component families by
  complete histories, and uses the excess and contact-face identities.
-/
