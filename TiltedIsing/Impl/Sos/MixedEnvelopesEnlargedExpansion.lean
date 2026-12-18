-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesThinNode
public import TiltedIsing.Impl.Sos.PositiveGroupingNodeEquiv

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

noncomputable local instance enlargedExpansionTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The enlarged overlap decomposition covers exactly the whole enlarged pattern
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedComponentUnion_union {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (⋃ A, sosEnlargedComponentUnion S h A) = sosEnlargedHistoryUnion S h := by
  ext q
  simp only [sosEnlargedComponentUnion, sosEnlargedHistoryUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨A, C, hC, hq⟩
    exact ⟨C, hq⟩
  · rintro ⟨C, hq⟩
    exact ⟨(sosEnlargedOverlapGraph S h).connectedComponentMk C, C,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩

/-- Distinct enlarged overlap components have disjoint enlarged patterns: sharing one
lozenge would join their base components by an edge of the enlarged overlap graph
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedComponentUnion_disjoint {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A B : (sosEnlargedOverlapGraph S h).ConnectedComponent) (hne : A ≠ B) :
    Disjoint (sosEnlargedComponentUnion S h A) (sosEnlargedComponentUnion S h B) := by
  apply Set.disjoint_left.mpr
  intro q hqA hqB
  obtain ⟨C, hCA, hqC⟩ := Set.mem_iUnion₂.mp hqA
  obtain ⟨D, hDB, hqD⟩ := Set.mem_iUnion₂.mp hqB
  have hCD : (sosEnlargedOverlapGraph S h).connectedComponentMk C =
      (sosEnlargedOverlapGraph S h).connectedComponentMk D := by
    by_cases he : C = D
    · exact congrArg _ he
    · apply SimpleGraph.ConnectedComponent.sound
      exact (show (sosEnlargedOverlapGraph S h).Adj C D from
        ⟨he, q, Finset.mem_inter.mpr ⟨hqC, hqD⟩⟩).reachable
  exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff A C).mp hCA).symm.trans
    (hCD.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff B D).mp hDB)))

/-- Every base footprint in an enlarged group remains inside that group's actual pattern.
Thus disjoint enlarged groups satisfy the base-footprint independence hypothesis. -/
theorem sosEnlargedComponentUnion_contains_base {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : (sosEnlargedOverlapGraph S h).ConnectedComponent)
    (C : (historyOverlapGraph h).ConnectedComponent) (hC : C ∈ A.supp) :
    (sosStackCoverComponentPeriodicTiles h C : Set _) ⊆ sosEnlargedComponentUnion S h A := by
  intro q hq
  exact Set.mem_iUnion₂.mpr ⟨C, hC, sosEnlargedComponentPattern_contains S h C hq⟩

/-- The entire enlarged coefficient is a sub-sum of the actual history budget on its
reference-face window. Every internal decomposition is already summed (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedCoefficient_le_restricted {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
      ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosRestrictedHistoryAllowed φ hφ (sosEnlargedBudgetWindow P) h then
          ENNReal.ofReal (Real.exp (-β * h.excess)) else 0 := by
  unfold sosEnlargedCoefficients
  apply ENNReal.tsum_le_tsum
  intro h
  by_cases hi : SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
      sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂))
  · rw [if_pos hi, if_pos (sosEnlargedSummandIncluded_allowed S h P hi)]
  · rw [if_neg hi]
    exact zero_le

/-- Absolute numerical budget for the actual enlarged coefficient and its fat part.
This proves the estimate part of the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`], without assuming coefficient locality. -/
theorem sosEnlargedCoefficient_uniformBudget :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1)
        (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) ∧
        sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) := by
  obtain ⟨C, β₀, ε, hC, hb⟩ := sosPositiveBudget_node
  refine ⟨C, β₀, hC, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hφ S P
  have hbudget := (hb β hβ).2.2.2 n Θ₁ Θ₂ φ hφ (sosEnlargedBudgetWindow P)
  have hbound := (sosEnlargedCoefficient_le_restricted S P).trans hbudget
  have htotal : sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) := by
    apply hbound.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_right (hb β hβ).2.2.1 (Nat.cast_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (sosEnlargedBudgetWindow_ncard_le (φ := φ) (hφ := hφ) P)
  refine ⟨htotal, le_trans ?_ htotal⟩
  rw [sosEnlargedCoefficient_eq_thin_add_fat]
  exact le_add_left le_rfl

end TiltedIsing.Impl.Sos

end
