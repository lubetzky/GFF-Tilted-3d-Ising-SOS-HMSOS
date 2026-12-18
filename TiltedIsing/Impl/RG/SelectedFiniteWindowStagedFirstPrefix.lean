-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedJointPrefix

/-! # The depth-one prefix with the completed seed shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The depth-one joint rows initialize the induction with the signed
seed shell, its forcing pair and the initial difference bound. -/
theorem StagedOrdinaryJointPrefixAt.first_of_rows_and_seedEdge
    {w : Window} {g κ κ' ρ ρplus ε η F : ℝ} {cap x δ : ℝ≥0∞}
    {q : ℕ → ℂ} {v pure : ℕ → ∀ l : SectorWord 0, VM l.1 0}
    {u : ℕ → ℝ → ∀ l : SectorWord 0, VM l.1 0}
    (hRows : StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus 1 cap x q (v 1) (pure 1) (u 1))
    (hEdge : StagedOrdinaryJointEdgeAt w g 0 (q 1) (v 0) (pure 0) (v 1) (pure 1) (u 0) (u 1))
    (hGuard : ∀ k ≤ 1, ‖q k‖ ≤ ε ∧ ‖zAt w g k‖ ≤ min η (1/201))
    (hDiff : nativeJetPlaneFamilyMass (fun l : SectorWord 0 => l.1) κ' ρ (stagedScale 1) (stagedScale 1)
      (fun l => selectedPlaneDirections ∘ l.2.1) (v 1-pure 1) ≤ δ)
    (hForcing :
      ‖zAt w g 1 - criticalComplexPrefixScalar w.D 0 (fun l => q l, fun l => zAt w g l)‖ ≤ F*|g| ∧
      ‖(q 1 - q 0) - coefficientRgPrescribedReferencePrefixBeta w.D 0
        (fun l => q l, fun l => zAt w g l)‖ ≤ F*|g|) :
    StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ 1 q v pure u := by
  refine ⟨?_,hGuard,?_,?_,?_⟩
  · intro j hj hle
    have he : j = 1 := by omega
    subst j
    exact hRows
  · intro j hj
    have he : j = 0 := by omega
    subst j
    exact hEdge
  · intro j hj hle
    have he : j = 1 := by omega
    subst j
    simpa only [Nat.sub_self,pow_zero,mul_one] using hDiff
  · intro j hj
    have he : j = 0 := by omega
    subst j
    simpa only [pow_zero,mul_one] using hForcing

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
