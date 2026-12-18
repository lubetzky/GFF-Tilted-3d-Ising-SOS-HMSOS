-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Contract

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressExhaustion
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Finset
open scoped Topology

/-- The tagged Item 5 price supplies one uniform ordinary-interaction
factor for a unit column when the signed untagged complement cancels
on every common cutoff. The signed sum from Item 5 fixes the readout. -/
theorem KernelChart.item5UnitComparison_with_ordinaryFactor_of_untaggedCancellation
    (D : KernelChart) {c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ}
    (hItem5 : D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hκ₀ : 0 < κ₀)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) (hρ : 0 < ρ) (hEnd : 0 < Cend)
    (hCz : 0 ≤ Cz) (hCs : 0 < Cs) :
    ∃ κWide bWide δ₀ η₀ C : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 1 ≤ bWide ∧
      0 < δ₀ ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ (X Y : Item5PrescribedExpansion D) {δ η aIn : ℝ} {a : ℕ → ℝ} {j : ℕ},
        0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ →
        X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a j →
        ∀ k ≤ j, ∀ e v w v' w',
          let o := Item5Observation.unit k e v w v' w'
          let A := Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o
          (∀ F : Item5Cutoff, open Classical in
            (∑ i ∈ (A.select F).filter (fun i => ¬∃ u, u ∈ A.ordinaryEndpoints i), A.coefficient i) = 0) →
          ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
            C * δ * memory (1 / 4) j k * activities j (1 / 4) aIn a := by
  classical
  obtain ⟨κ, κWide, b, bWide, δ₀, η₀, τ, hκ, hκWide, hκW, _, _, hb, hbWide,
    _, hδ₀, hδSize, hη₀, hBounds⟩ := hItem5 hc₁ hcΓ hM hκ₀ hℓ hℓ₁ hρ hEnd hCz hCs
  obtain ⟨C, hC, hOne⟩ := hBounds 1 Nat.one_pos
  refine ⟨κWide, bWide, δ₀, η₀, (1 + Cz) * C, (mul_pos (by positivity) hκ).trans_le hκWide,
    hκW, (show 1 ≤ 2 * b by linarith only [hb]).trans hbWide, hδ₀, hη₀, by positivity, ?_⟩
  intro X Y δ η aIn a j hδ hδ' hη hη' hX hY hDiff k hk e v w v' w' o A hCancel
  obtain ⟨hWeighted, _, hSum, _⟩ := hOne X Y δ η j aIn a hδ hδ' hη hη' hX hY hDiff
  let q := (1 + Cz) * δ
  have hq : 0 ≤ q := by positivity
  have hδ₁ : δ ≤ 1 := hδ'.trans ((le_max_left ..).trans (hδSize.trans
    ((min_le_left ..).trans (by norm_num))))
  have hBudget (P : Item5PrescribedExpansion D)
      (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j) :
      P.OrdinaryEndpointBudget κWide bWide j Set.univ q := by
    refine ⟨fun _ => hP.2.1.trans (ENNReal.ofReal_le_ofReal ?_), fun t ht _ => ?_⟩
    · exact le_mul_of_one_le_left hδ (by linarith)
    · obtain ⟨h₁, h₂, _⟩ := hP.2.2.2.2.2.2 t ht
      have hSq : δ ^ 2 ≤ δ := by
        simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hδ₁ hδ
      change ‖(P.history t).1‖ + ‖(P.history t).2‖ ≤ (1 + Cz) * δ
      nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hSq hCz]
  have hSumUnit := hSum o (show o.atOrder 1 j from ⟨rfl, hk⟩)
  have hLim := hSumUnit.comp (A.tendsto_supportedWindow
    (Item5Observation.nested_addressChronological X.toPrimitive Y.toPrimitive j o))
  letI := Item5Cutoff.exhaustion_neBot
  apply le_of_tendsto hLim.norm
  refine Filter.Eventually.of_forall fun F => ?_
  let keep (i : A.Ix) := ∃ u, u ∈ A.ordinaryEndpoints i
  have hKeep : (∑ i ∈ A.supportedWindow F, A.coefficient i.val) =
      ∑ i ∈ (A.select F).filter keep, A.coefficient i := by
    rw [A.sum_supportedWindow F]
    unfold Item5AddressFamily.restrict Item5FiniteExpansion.value
    rw [← Finset.sum_filter_add_sum_filter_not (A.select F) keep, hCancel F, add_zero]
  have hMass := ((hWeighted F (fun _ _ => ∅)).2 Set.univ q hq
    (hBudget X hX) (hBudget Y hY)).2.2.2 rfl k hk e v w v' w'
  change ‖∑ i ∈ A.supportedWindow F, A.coefficient i.val‖ ≤ _
  rw [hKeep]
  apply (norm_sum_le _ _).trans
  convert hMass using 1
  · simp only [Item5AddressFamily.markedMass, Set.mem_univ, and_true, Finset.sum_empty,
      mul_zero, Real.exp_zero, mul_one, keep, o, A]
  · unfold q
    ring

end TiltedIsing.Impl.RG.Packet3
