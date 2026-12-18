-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRouting
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionCut
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRouting
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
import TiltedIsing.Impl.RG.CriticalFlowReferenceLocalizedVertices
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-! # Ordinary momentum support of the folded local vertices -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped BigOperators

/-- At a positive folded receiver, a neutral word with at most four legs
cannot have nonzero reciprocal total momentum. The radius is that of the
actual folded Taylor line (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedVertex_momentum_eq_zero_of_degree_le_four
    (D : InfraredShellData) {j n : ℕ} (hj : 1 ≤ j) (hn : n ≤ 4)
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ)
    (hfermi : jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero)) = 0)
    (hq : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius D j) α q) :
    ∑ i, infraredPhysicalMomenta chartCellFermi α q i = 0 := by
  let R := chartCellSamplingRadius D j
  apply reciprocalMomentum_eq_zero_of_norm_lt hq.2
  rw [jetPhysicalMomentum_sum, hfermi, zero_add, jetQuasiMomentum]
  calc
    ‖∑ i, jetLabelSign (α i) • q i‖ ≤ ∑ i, ‖jetLabelSign (α i) • q i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, R := by
      apply Finset.sum_le_sum
      intro i _
      have hsign : ‖jetLabelSign (α i)‖ = 1 := by unfold jetLabelSign; split <;> norm_num
      rw [norm_smul, hsign, one_mul]
      exact (norm_le_referenceMomentumNorm (q i)).trans (hq.1 i)
    _ = (n : ℝ) * R := by simp
    _ ≤ 4 * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (chartCellSamplingRadius_pos D j).le
    _ < 2 * Real.pi := foldedSamplingRadius_four_lt D hj

private theorem foldedLocalSupport_of_neutral
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j) (K : JetKernel chartCellFermi)
    (hK : ∀ n (a : Fin n → JetLeg) x, K.value n a x ≠ 0 →
      n ≤ 4 ∧ jetWordMomentum chartCellFermi a = 0) :
    K.ExactMomentumSupport (chartCellSamplingRadius D j) := by
  intro n α q hq hne
  by_contra h
  have hz (m : Fin (n + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
      K.value (n + 1) (fun i => (α i, m i)) x.val = 0 := by
    by_contra hnz
    obtain ⟨hd, hm⟩ := hK _ _ _ hnz
    exact h (foldedVertex_momentum_eq_zero_of_degree_le_four D hj hd α q hm hq)
  exact hne (by simp [JetKernel.symbol, hz])

/-- The centered fresh quartic and every Taylor local polynomial obey
the support needed by the folded routed contractions. -/
theorem foldedLocalize_exactMomentumSupport [JetSamplingKernel] (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (s : ℝ) (l : JetLocalCoefficients) :
    (JetKernel.localize chartCellFermi s l).ExactMomentumSupport (chartCellSamplingRadius D j) := by
  apply foldedLocalSupport_of_neutral D hj
  intro n a x h
  refine ⟨?_, JetKernel.localize_wordMomentum_eq_zero_of_nonzero _ _ _ _ _ _ h⟩
  rcases (JetKernel.localize_vertexSupport _ _ _ _ _ _ h).2 with h₂ | h₄ <;> omega

/-- The spatially spread quadratic stencil still has a neutral two-leg
word. This permits its use in the receiver support induction. -/
theorem foldedQuadraticRow_exactMomentumSupport (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (F : Fin 2 → Position → ℂ) :
    (preparedParentQuadraticRow F).ExactMomentumSupport (chartCellSamplingRadius D j) := by
  apply foldedLocalSupport_of_neutral D hj
  intro n a x h
  have hd := (preparedParentQuadraticRow_support F n a x h).1
  refine ⟨by omega, ?_⟩
  by_contra hm
  apply h
  unfold preparedParentQuadraticRow
  apply JetKernel.ofRelative_support_pred _ _ (fun {_} a => jetWordMomentum chartCellFermi a = 0)
    (fun _ a π => by rw [jetWordMomentum_comp]) ?_ n a x hm
  intro d c y hc
  rcases d with _ | _ | d
  · rfl
  · apply Finset.sum_eq_zero
    intro w _
    rw [ite_eq_right]
    intro hw
    exact hc (hw ▸ jetQuadraticWord_momentum chartCellFermi w JetMultiIndex.zero)
  · rfl

/-- The phased quartic used with the folded covariance has exact
conservation on the closed receiver plateau. Its sampled spatial
offset does not change the neutral label word. -/
theorem preparedParentPrintedQuarticKernel_exactMomentumSupport (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (w : ℂ) :
    (preparedParentPrintedQuarticKernel D j w).ExactMomentumSupport
      (chartCellSamplingRadius D j) := by
  apply foldedLocalSupport_of_neutral D hj
  intro n a x h
  have hlocal :
      (jetLocalQuartic chartCellFermi (w / 2)).value n a x ≠ 0 →
        n ≤ 4 ∧ jetWordMomentum chartCellFermi a = 0 := by
    intro h
    unfold jetLocalQuartic at h
    obtain ⟨rfl, π, hπ⟩ := JetKernel.onsite_nonzero_word chartCellFermi 4 _ _ _ _ _ (w / 2) n a x h
    refine ⟨by omega, ?_⟩
    rw [← jetWordMomentum_comp _ _ π, show a ∘ π = jetQuarticWord from hπ,
      jetQuarticWord_momentum]
  have hcarry :
      (preparedParentCarryKernel (chartCellSamplingRadius D j) w).value n a x ≠ 0 →
        n ≤ 4 ∧ jetWordMomentum chartCellFermi a = 0 := by
    intro hc
    by_contra hn
    apply hc
    unfold preparedParentCarryKernel
    apply JetKernel.ofRelative_support_pred _ _
      (fun {n} a => n ≤ 4 ∧ jetWordMomentum chartCellFermi a = 0)
      (fun _ a π => by rw [jetWordMomentum_comp]) ?_ n a x hn
    intro d b y hb
    rcases d with _ | _ | _ | _ | d
    · rfl
    · rfl
    · rfl
    · have hne : b ≠ jetQuarticWord := by
        rintro rfl
        exact hb ⟨le_rfl, jetQuarticWord_momentum _⟩
      simp [preparedParentCarryRelative, hne]
    · rfl
  have hsum : (jetLocalQuartic chartCellFermi (w / 2)).value n a x +
      (preparedParentCarryKernel (chartCellSamplingRadius D j) w).value n a x ≠ 0 := h
  by_cases hq : (jetLocalQuartic chartCellFermi (w / 2)).value n a x = 0
  · rw [hq, zero_add] at hsum
    exact hcarry hsum
  · exact hlocal hq

end TiltedIsing.Impl.Reference.GMT17Printed
