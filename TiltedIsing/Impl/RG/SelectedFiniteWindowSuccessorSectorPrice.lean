-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowEngineeringSectorEnvelope
public import TiltedIsing.Impl.RG.FiniteWindowStagedSeminorm
import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # From a priced successor fibre to its receiving variation bound -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The sector price can be chosen before reading any of the outgoing
colours. Its variation bounds use the outgoing dyadic radius and exactly
the same engineering coefficient for the torus and plane word. -/
theorem finiteWindowSuccessorSectorPrice_of_engineeringPrices {m : ℕ}
    (κ ρ : ℝ) (hρ : 0 < ρ) (j : ℕ)
    (E : (Fin m → Fin 3) → SectorWord m → ℝ≥0∞)
    (hE : ∀ col, (∑' q, E col q) < ⊤) :
    let R := ((2 : ℝ)^j)⁻¹ / 2
    let tag (q : SectorWord m) : PlaneInputIndex := ⟨q.1,m,q.2⟩
    ∃ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) ∧
      (∑' p, envelopeActivity ρ 1 (j+1) M p) < ⊤ ∧
      (∀ (q : SectorWord m) (T : ℝ) [Fact (0 < R*T)] (μ : VM q.1 m),
        nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) μ ≤ E q.2.2 q →
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation) ≤ M (tag q)) ∧
      ∀ (q : SectorWord m) (μ : VM q.1 m),
        nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ ρ R R
          (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => μ) ≤ E q.2.2 q →
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation) ≤ M (tag q) := by
  classical
  intro R tag
  let e (q : SectorWord m) := E q.2.2 q
  have hSum (F : Finset (Fin m → Fin 3)) :
      (∑' q, ∑ col ∈ F, E col q) = ∑ col ∈ F, ∑' q, E col q := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert col F hcol ih =>
      simp only [Finset.sum_insert hcol, ENNReal.tsum_add, ih]
  have he : (∑' q, e q) < ⊤ := by
    refine (ENNReal.tsum_le_tsum (g := fun q => ∑ col, E col q) (fun q => ?_)).trans_lt ?_
    · exact Finset.single_le_sum (f := fun col => E col q) (fun _ _ => bot_le) (Finset.mem_univ q.2.2)
    · rw [hSum]
      exact ENNReal.sum_lt_top.mpr fun col _ => hE col
  obtain ⟨M,hM,hActivity,hPrice⟩ := finiteWindowSectorVariationEnvelope_of_engineeringPrice ρ hρ (j+1) e he
  have hR : ((2 : ℝ)^(j+1))⁻¹ = R := by
    change stagedScale (j+1) = stagedScale j / 2
    exact stagedScale_succ j
  refine ⟨M,hM,(hActivity 1 zero_le_one).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he),?_,?_⟩
  · intro q T hT μ hμ
    apply hPrice q
    rw [hR]
    exact hμ
  · intro q μ hμ
    apply hPrice q
    rw [hR]
    simpa only [nativeJetPlaneFamilyMass,tsum_fintype,Finset.univ_unique,Finset.sum_singleton] using hμ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
