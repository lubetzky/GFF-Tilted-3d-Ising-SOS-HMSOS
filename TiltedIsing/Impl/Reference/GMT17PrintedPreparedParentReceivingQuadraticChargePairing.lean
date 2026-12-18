-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticStencil
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticFold
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import Mathlib.Tactic

/-! # Two-leg charge transport on the full positive-shell support -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory Set

private theorem integrable_quadraticConservingTest {j : ℕ} (q : Probe j 2)
    (F : FreeMomenta 1 → ℂ) (hF : Continuous F) :
    Integrable (fun p => F p * conservingWeight q p) := by
  let K : Set (FreeMomenta 1) := univ.pi fun i => tsupport (q.packet i.succ).density
  have hK : IsCompact K := isCompact_univ_pi fun i => (q.packet i.succ).hasCompactSupport
  have hweight : Continuous (conservingWeight q) :=
    continuous_finsetProd _ fun i _ => (q.packet i).smooth.continuous.comp (continuous_conservingMomenta i)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (ContinuousOn.integrableOn_compact hK
    (hF.mul hweight).continuousOn)
  intro p hp
  obtain ⟨i, hi⟩ : ∃ i : Fin 1, p i ∉ tsupport (q.packet i.succ).density := by
    by_contra! he
    exact hp (fun i _ => he i)
  have hz : (q.packet i.succ).density (p i) = 0 := by
    by_contra h
    exact hi (subset_tsupport _ h)
  simp only [Pi.mul_apply, conservingWeight]
  rw [Finset.prod_eq_zero (Finset.mem_univ i.succ) (by simpa [conservingMomenta] using hz), mul_zero]

/-- The two-leg charge pairing unwraps the diagonal Majorana terms,
so the full tested rotation uses the same conserving density as the
local germ. Nonreciprocal terms vanish on the actual packet supports. -/
theorem preparedParent_chargeQuadratic_conservingPairing {j : ℕ} (q : Probe (j + 1) 2)
    (F : (Fin 2 → Fin 4) → (Fin 2 → Momentum) → ℂ) (hF : ∀ γ, Continuous (F γ)) :
    (∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ)) =
      conservingPairing q (preparedParentChargeDensity q.color F ∘ conservingMomenta) := by
  classical
  let V (γ : Fin 2 → Fin 4) (p : Fin 2 → Momentum) : ℂ :=
    if γ 0 = γ 1 then F γ p * ∏ i, (chartMajoranaInverseEntry (γ i) (q.color i) *
      positionCharacter (p i) (chartCellSite (q.color i) 0)) else 0
  have he (γ : Fin 2 → Fin 4) : torusPairing (preparedParentChargeProbe q γ) (F γ) =
      conservingPairing q (V γ ∘ conservingMomenta) := by
    by_cases h : γ 0 = γ 1
    · have hc : γ = fun _ => γ 0 := by funext i; fin_cases i <;> simp [h]
      rw [preparedParent_diagonal_torusPairing_eq_conservingPairing _ (γ 0) hc]
      unfold conservingPairing
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      simp only [Function.comp_apply, V, h, ite_true, conservingWeight,
        preparedParentChargeProbe, preparedParentChargePacket, ← mul_assoc]
      rw [Finset.prod_mul_distrib]
      simp only [mul_assoc]
    · rw [mixed_inner_torusPairing_zero j _ h]
      simp [V, h, conservingPairing]
  simp_rw [he]
  unfold conservingPairing
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · simp only [V, preparedParentChargeDensity, quadratic_reciprocal_iff, Function.comp_apply,
      Finset.sum_mul]
  · intro γ _
    apply integrable_quadraticConservingTest
    apply Continuous.comp _ continuous_conservingTuple
    unfold V
    split_ifs
    · apply (hF γ).mul
      apply continuous_finsetProd
      intro i _
      unfold positionCharacter
      fun_prop
    · exact continuous_const

private theorem bareUnary_top_quadraticSymbol (a w : ℝ) (e : BareEndpoint) (he : 0 < e.degree)
    (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (γ : Fin 2 → Fin 4) (p : Fin 2 → Momentum) :
    (ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 s).symbol 0 γ p =
      topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0 γ p := by
  have hs : topPlacementEquiv (fun _ : Fin 1 => e) s = (fun i => Fin.elim0 i) :=
    funext fun i => Fin.elim0 i
  have h := top_words_eq_append a w (fun _ : Fin 1 => e) s
  change ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 s =
    (e.words a 0 ++ contractFastWords 0 0
      (placedBareMonomial a (fun _ : Fin 1 => e) (topPlacementEquiv (fun _ : Fin 1 => e) s))) at h
  rw [h, hs, TreeWords.symbol_append_eq]
  have hbare : (e.words a 0).symbol 0 γ p = 0 := by
    simp [BareEndpoint.words, TreeWords.symbol, ne_of_gt he]
  rw [hbare, zero_add, contractFastWords_symbol_top]
  rfl

/-- The diagonal prepared symbol of an actual shell-one unary contour
is the raw fast symbol minus its physical sine jet. Field rescaling
acts once on both terms. -/
theorem printedPreparedBare_unaryPreparedQuadratic_symbol
    (a w z : ℝ) (e : BareEndpoint) (he : 0 < e.degree)
    (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (c : Fin 4) (p : Momentum) :
    let P := ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 s
    let F (q : Momentum) := topPlacementFastSymbol a (fun _ : Fin 1 => e)
      (fun i : Fin 0 => Fin.elim0 i) 0 (fun _ => c) ![-q, q]
    TreeWords.symbol (P.flatMap (prepareWord z)) 0 (fun _ => c) ![-p, p] =
      rescaleEven z 0 * (F p - printedQuadraticSineJet F p) := by
  intro P F
  rw [printedPreparedWordsQuadratic_symbol]
  simp_rw [show ∀ q : Fin 2 → Momentum, P.symbol 0 (fun _ => c) q =
    topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0 (fun _ => c) q
    from bareUnary_top_quadraticSymbol a w e he s _]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
