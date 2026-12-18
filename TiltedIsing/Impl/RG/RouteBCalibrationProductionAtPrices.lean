-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBUniformItem5ScalarExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationContract
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Contract

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationProjection
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedProductionAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory
import Mathlib.Tactic

/-! # Higher-order signed production at the admitted Route B prices -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The physical production exhaustion supplies the one-sided observations
at the common predecessor prices. The scalar observations use the bare
vacuum cutoff bound at shell zero and the predecessor bound thereafter. -/
theorem physical_production_tendsto_of_calibrationPredecessors
    (AD : AdaptedInfraredCutoffData) :
    let D := physicalKernelChart AD false
    ∀ {k κ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ δ : ℝ} {j : ℕ}
      (P : Item5PrescribedExpansion D),
      0 < κ → κ ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose →
      0 ≤ τ → κ + 12 * τ ≤ k → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ k →
      1 ≤ b → 1 ≤ B₀ → 0 < c₁ → 0 < cΓ → 0 < ρ → 0 ≤ Cs →
      0 ≤ δ → δ ≤ ε → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      P.Admissible k (2 * b) ρ Cend Cz Cs c₁ cΓ 1 δ 0 j →
      (∀ m, ∃ E ET S ST, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds D k ρ Cend Cz Cs c₁ cΓ 1 κ τ b ε B₀ m E ET S ST) →
      ∀ o : Item5Observation, (∀ a e v w v' w', o ≠ .unit a e v w v' w') →
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite P.toPrimitive F.1 F.2 j o)
          Item5Cutoff.exhaustion (𝓝 (Item5Observation.production P.toPrimitive j o)) := by
  intro D k κ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ δ j P hκ hrate hτ hspace hline hb hB₀ h₁ hΓ
    hρ hCs hδ hδε hdegree hP hPred o ho
  have hValid (l : ℕ) : D.sampler.Valid D.shell (l + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (l + 1)
  have hSelf := self_differenceBudget P k (2 * b) ρ c₁ cΓ 1 0 j
  have hExhaust :=
    physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose_spec.2
      AD P P hκ hrate hτ hspace hline hb hB₀ h₁ hΓ zero_le_one hρ hCs hδ hδε le_rfl
      hdegree hP hP hSelf hPred
  cases o with
  | remainder e n l x => exact (hExhaust.1 (j + 1) le_rfl).2 e n l x
  | bilinear e v w => exact hExhaust.2.1 j le_rfl e v w
  | unit a e v w v' w' => exact (ho a e v w v' w' rfl).elim
  | scalar e =>
    suffices ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Item5Cutoff,
        (P.toPrimitive.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K by
      obtain ⟨K, hK, hMass⟩ := this
      exact hExhaust.2.2.1 j le_rfl e K hK hMass
    by_cases hj : j = 0
    · subst j
      obtain ⟨E, ET, S, ST, _, _, pred⟩ := hPred 0
      have hTag : P.OrdinaryEndpointBudget k (2 * b) 0 ∅ 0 := by simp [OrdinaryEndpointBudget]
      obtain ⟨_, _, _, hδ₁, _, _, hU, hLam, _, _⟩ :=
        pred P P 0 Item5Cutoff.empty ∅ hδ hδε le_rfl le_rfl hP hP hSelf hTag hTag
          none 0 le_rfl le_rfl false
      let U := max 1 (max (B₀ + D.item5OrdinaryBranchLocalConstant b 1)
        ((Item5InputComponent.all.card : ℝ) * (B₀ + D.item5OrdinaryBranchLocalConstant b 1)))
      have hU₁ : 1 ≤ U := le_max_left _ _
      have hLamδ : c₁ / cΓ * δ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hU₁) (div_nonneg h₁.le hΓ.le)).trans hLam
      have hb₀ : 0 < b := zero_lt_one.trans_le hb
      have hbb : b ≤ 2 * b := by linarith
      have hWide : 4 * (Real.sqrt cΓ / (2 * b)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hb₀ hbb)
          (by norm_num)).trans (hdegree.trans (by norm_num))
      obtain ⟨K, hK, hMass⟩ :=
        P.exists_vacuumCutoffMass_zero_le_of_admissible hValid e hP
          (by positivity) hρ hδ hδ₁ hLamδ hWide
      exact ⟨K, hK, hMass⟩
    · exact hExhaust.2.2.2 j le_rfl hj e

/-- At higher orders the one-sided limits and finite marked bounds give both
the signed chronological comparison and the quantitative Item 5 observation.
The cutoff limits exclude unit reads, which occur only at order one. -/
theorem markedProduction_of_higherOrderLimits
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    {κ b C η aIn : ℝ} {a : ℕ → ℝ} {m j : ℕ}
    (hm : 1 < m) (hb : 0 < b)
    (hfinite : X.FiniteMarkedBounds Y hValid κ b C η m j aIn a)
    (hX : ∀ o : Item5Observation, (∀ k e v w v' w', o ≠ .unit k e v w v' w') →
      Tendsto (fun F : Item5Cutoff => Item5Observation.finite X.toPrimitive F.1 F.2 j o)
        Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X.toPrimitive j o)))
    (hY : ∀ o : Item5Observation, (∀ k e v w v' w', o ≠ .unit k e v w v' w') →
      Tendsto (fun F : Item5Cutoff => Item5Observation.finite Y.toPrimitive F.1 F.2 j o)
        Item5Cutoff.exhaustion (𝓝 (Item5Observation.production Y.toPrimitive j o))) :
    X.MarkedHasSum Y m j ∧ X.ObservationBounds Y κ b C η m j aIn a := by
  have hNonunit (o : Item5Observation) (ho : o.atOrder m j) :
      ∀ k e v w v' w', o ≠ .unit k e v w v' w' := by
    rintro k e v w v' w' rfl
    exact (ne_of_gt hm) ho.1
  refine ⟨?_, observationBounds_of_finiteMarkedBounds_and_limits X Y hValid κ b C η m j aIn a
    hb.le hfinite fun o ho => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine X.markedHasSum_of_finiteMarkedBounds_and_limits Y hValid κ b C η n j aIn a
      hb hfinite (fun o ho Z hZ => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl
    · exact hX o (hNonunit o ho)
    · exact hY o (hNonunit o ho)
  · have hn := ho.elim id (hNonunit o)
    exact (hY o hn).sub (hX o hn)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
end
