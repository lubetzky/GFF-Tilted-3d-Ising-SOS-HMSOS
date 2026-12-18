-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgMarkedPatterns
public import TiltedIsing.Impl.RG.SosRgMarkedNumerical
import TiltedIsing.Impl.RG.HmsosRgAssemblyTorus
import TiltedIsing.Impl.RG.PeriodicMarkedFatGeometry
import TiltedIsing.Impl.RG.RGMarkedFatUnionLemma
import TiltedIsing.Impl.RG.HmsosRgMarkedEnvelopeInstance

/-! # Fatness of the merged SOS supports -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Filter Topology
open scoped Classical
noncomputable section

/-- The SOS witness error in the boundary-layer estimate for six-class patterns. -/
def sosRgMarkedWitnessError (β : ℝ) : ℝ :=
  70 / historyRadius β + 32 *
    (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))

theorem sosRgMarkedWitnessError_tendsto :
    Tendsto sosRgMarkedWitnessError atTop (𝓝 0) := by
  have hδ : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have h := (markedMergedFatnessError_tendsto sosMarkedWitnessConstant).sub (hδ.const_mul 32)
  have hEq : (fun β => (markedMergedFatnessError sosMarkedWitnessConstant β -
      32 * historyThinThreshold β) / 64) = sosRgMarkedWitnessError := by
    funext β
    unfold sosRgMarkedWitnessError markedMergedFatnessError
    ring
  rw [← hEq]
  simpa only [mul_zero, sub_zero, zero_div] using h.div_const 64

theorem sosRgMarkedWitnessError_pos {β : ℝ} (hβ : 0 < β) (hR : 2 ≤ historyRadius β) :
    0 < sosRgMarkedWitnessError β := by
  have hRpos : 0 < historyRadius β := by linarith
  have hδ : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ.le _
  have hL : 0 ≤ historyLength β := by unfold historyLength; positivity
  have hB := historyBudget_pos hβ
  have hC := sosMarkedWitnessConstant_properties.1
  unfold sosRgMarkedWitnessError
  positivity

/-- Every marked pattern is fat on the physical torus, with a vanishing error. -/
theorem sosRgMarkedPatterns_fat {β : ℝ} {n a b : ℕ+} {T : RGTorusShape}
    (hβ : 0 < β) (hR : 2 ≤ historyRadius β) (hT : T = hmsosRgTorusShape n a b)
    (hL : rgPeriodLattice T.basis = diagonalLattice n a b) (P : RGTorusPattern T)
    (hP : P ∈ sosRgMarkedPatterns β T hL) :
    rgIsFatTorusPattern T P ⟨sosRgMarkedWitnessError β, sosRgMarkedWitnessError_pos hβ hR⟩
      ⟨historyRadius β / 2, by linarith⟩ := by
  obtain ⟨_, root, p, hp, _⟩ := (mem_sosRgMarkedPatterns hL P).mp hP
  have hδ : 0 ≤ sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β) := by
    have hC := sosMarkedWitnessConstant_properties.1
    have hB := historyBudget_pos hβ
    unfold historyThinThreshold historyLength
    positivity
  have h := p.isFatTorus hR hδ
  rw [hp] at h
  exact hmsosRgFatPattern_of_shape n a b T hT hL P _ _ h

/-- Fatness of a union contributing to the fat allocation. This works for
connected partial matchings on the full torus carrier. -/
theorem sosRgMarkedFatPart_isFat_of_constituents {T : RGTorusShape}
    (ct cf : RGTorusPattern T → ℝ) (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (ε r : {t : ℝ // 0 < t})
    (hw : ∀ P ∈ marked, rgIsFatTorusPattern T P ε r)
    (hf : ∀ P, cf P ≠ 0 → rgIsFatTorusPattern T P ε r)
    (P : RGTorusPattern T) (hne : rgMarkedFatPart ct cf marked x s δ P.val ≠ 0) :
    rgIsFatTorusPattern T P ⟨64 * ε.val + 32 * δ, by have := ε.property; positivity⟩ r := by
  obtain ⟨W, C, G, hW, _, _, hWU, hC, hGC, hGmass, _, hCf⟩ :=
    rgMarkedFatPart_ne_zero ct cf marked x s δ P.val hne
  have hCsz : ∑ Q ∈ C, rgTorusPatternSize Q ≤ P.val.card := by
    exact_mod_cast rgMarkedOverlapFamily_size_le hC
  have hWsz : rgTorusPatternSize W ≤ P.val.card := Finset.card_le_card hWU
  have hU : P.val = W.val ∪ ((C \ G) ∪ G).biUnion (fun Q => Q.val) := by
    rw [Finset.sdiff_union_of_subset hGC]
    exact hC.2.2.2.symm
  have hsize : rgTorusPatternSize W + ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ 2 * P.val.card := by
    have : ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ ∑ Q ∈ C, rgTorusPatternSize Q :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  apply rgMarkedUnion_isFat P W (C \ G) G δ hδ ε r hU hsize hGmass.le
  intro Q hQ
  rcases Finset.mem_insert.mp hQ with rfl | hQ
  · exact hw _ hW
  · exact hf _ (hCf _ hQ)

end
end TiltedIsing.Impl.RG
