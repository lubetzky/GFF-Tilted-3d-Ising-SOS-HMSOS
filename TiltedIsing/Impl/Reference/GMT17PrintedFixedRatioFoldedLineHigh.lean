-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSchedule
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioScheduleHigh
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentHighPrefix
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryUnary
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Higher-degree induction for actual folded line schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem freshCut_higherDegree_zero (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut : ℕ) (θ : ℕ → ℂ) (l : ℕ) :
    chartHigherDegree ((printedFixedRatioFoldedLineSchedule D a w z cut θ).fresh l) =
      JetKernel.zero chartCellFermi := by
  have hK : chartHigherDegree (jetLocalQuartic chartCellFermi ((w l : ℂ) / 2)) = JetKernel.zero chartCellFermi := by
    apply JetKernel.ext_value
    funext n α x
    by_cases hn : 4 < n
    · simp [chartHigherDegree, hn, jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega, JetKernel.zero]
    · simp [chartHigherDegree, hn, JetKernel.zero]
  change chartHigherDegree (if l < cut then _ else _) = _
  split
  · exact hK
  · rw [preparedParentPrintedQuarticKernel]
    have hC := carryKernel_higherDegree_zero (chartCellSamplingRadius D l) (w l)
    apply JetKernel.ext_value
    funext n α x
    by_cases hn : 4 < n
    · have h₁ := congrArg (fun K : JetKernel chartCellFermi => K.value n α x) hK
      have h₂ := congrArg (fun K : JetKernel chartCellFermi => K.value n α x) hC
      simp only [chartHigherDegree, ite_eq_left hn, JetKernel.zero] at h₁ h₂
      simp only [chartHigherDegree, ite_eq_left hn, JetKernel.add, JetKernel.zero, h₁, h₂, add_zero]
    · simp [chartHigherDegree, hn, JetKernel.zero]

/-- A quadratic high-degree seed on the actual shell-one family
propagates with one common quadratic bound through all folded line and
fresh cuts. The seed here is independent of the later choices. -/
theorem printedFixedRatioFoldedLineSchedule_higherDegreeMass_of_seed (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∀ Q : ℝ, 0 ≤ Q → ∃ Q' ε : ℝ, 0 < Q' ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      let seed := printedPreparedShellOneSeed D a (z 1)
      (∑' i, wickJoinedNormAt (chartHigherDegree (seed.term i)) κ b (infraredScale D 1)) ≤
        ENNReal.ofReal (Q * η ^ 2) →
      ∀ (θ : ℕ → ℂ), (∀ l, ‖θ l‖ ≤ 1) → ∀ cut j : ℕ,
        let S := printedFixedRatioFoldedLineSchedule D a w z cut θ
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        (∑' i, wickJoinedNormAt (chartHigherDegree ((S.input ζ j).term i)) κ b (infraredScale D (j + 1))) ≤
          ENNReal.ofReal (Q' * η ^ 2) := by
  obtain ⟨cap, c₁, cΓ, hcap, h₁, hΓ, H⟩ := printedFixedRatioFoldedLineSchedule_joinedMass D
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨bM, hbM, H⟩ := H κ hκ hk
  obtain ⟨bG, hbG, hGram, hSelf⟩ := jetFlow_choose_degree 1 cΓ
  let b₀ := max bM bG
  refine ⟨b₀, hbM.trans (le_max_left _ _), ?_⟩
  intro b hb Q hQ
  have hbM' := (le_max_left bM bG).trans hb
  have hbG' := (le_max_right bM bG).trans hb
  have hb₁ := hbM.trans hbM'
  have hb' := zero_lt_one.trans_le hb₁
  obtain ⟨C, δ, hC, hδ, H⟩ := H b hbM'
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let lam := c₁ / cΓ
  let B := c + L
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hWeight := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG) hbG'
  have hL' : L ≤ (jetFlowDecay - c) / 2 := by
    have hNonneg : 0 ≤ 4 * jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      positivity
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt cΓ / b) hWeight 2) hNonneg
    exact h.trans (by simpa only [mul_one, c] using hSelf)
  have hB : B < 1 := by
    have hq : jetFlowDecay < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [jetFlowDecay])
    have hc : c < jetFlowDecay := jetSharp_rate_gap
    dsimp only [B]
    linarith only [hL', hq, hc]
  let Q' := Q + (2 * lam * C ^ 2) / (1 - B)
  let ε := min δ (1 / (1 + lam * C))
  have hQ' : 0 < Q' := by dsimp only [Q']; positivity
  refine ⟨Q', ε, hQ', lt_min hδ (by positivity), ?_⟩
  intro η hη hε a w z ha hw hz seed hSeed θ hθ cut j S ζ
  have hGuard (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  have hRes (u : ℂ) (hu : ‖u - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖u‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve u hu
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at h
    linarith only [h, (mul_le_mul_of_nonneg_left hWeight (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  have hSmall : lam * (C * η) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 1 + lam * C by positivity)).mp (hε.trans (min_le_right _ _))
    nlinarith only [h, hη]
  have hData := H η hη (hε.trans (min_le_left _ _)) a w z ha hw hz θ hθ cut
  have hRead (j : ℕ) :
      (∑' i, wickJoinedNormAt (chartHigherDegree ((S.input ζ j).term i)) κ b (infraredScale D (j + 1))) =
        ∑' i, wickJoinedNormAt (chartHigherDegree ((S.inherit ζ j).term i)) κ b (infraredScale D (j + 1)) := by
    change (∑' i : Unit ⊕ (S.inherit ζ j).Ix, _) = _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp only [PrintedFixedRatioSchedule.input, KernelRoots.insert, Sum.elim_inl, Sum.elim_inr,
      tsum_fintype, Fintype.sum_unique, show chartHigherDegree (S.fresh (j + 1)) = _ from
        freshCut_higherDegree_zero D a w z cut θ _]
    simp [wickJoinedNormAt, JetKernel.zero]
  rw [hRead]
  induction j with
  | zero =>
    have h : Q ≤ Q' := le_add_of_nonneg_right (by positivity)
    exact hSeed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (sq_nonneg _)))
  | succ j ih =>
    obtain ⟨hI, hU, ⟨G⟩⟩ := hData j
    have hHigh : (∑' i, wickJoinedNormAt (chartHigherDegree ((S.input ζ j).term i))
        κ b (infraredScale D (j + 1))) ≤ ENNReal.ofReal (Q' * η ^ 2) := by
      rw [hRead]
      exact ih
    have hP (K : JetKernel chartCellFermi) : chartHigherDegree (S.prepare (j + 2) K) = chartHigherDegree K :=
      printedPreparedReceivingRepresentative_high_eq D (j + 2) K
    have h := S.higherDegree_receiving_le_of_localBounds D ζ j hκ.le hb'
      (show 0 ≤ C * η by positivity) (show 0 ≤ Q' * η ^ 2 by positivity)
      hSmall G (hGuard _) (hRes _ (hGuard _)) hI hP hU hHigh
    exact h.trans (ENNReal.ofReal_le_ofReal (highStep_budget_le hB hQ))

end TiltedIsing.Impl.Reference.GMT17Printed
