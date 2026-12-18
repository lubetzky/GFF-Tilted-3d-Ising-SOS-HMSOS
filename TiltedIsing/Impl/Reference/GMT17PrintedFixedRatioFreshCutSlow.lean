-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutScale
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSlow
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedCarry
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryTrim
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # The common fresh local readout on the all-slow output -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The fresh defect has zero quadratic and quartic local jets. The
quartic identity uses the sampled Fourier symbol at zero momentum. -/
theorem preparedParentCarryKernel_localReadout_zero (D : InfraredShellData)
    (l : ℕ) (w : ℂ) (s : ℝ) :
    jetFlowLocalEncode ((preparedParentCarryKernel (chartCellSamplingRadius D l) w).localReadout s) = 0 := by
  let d := chartCellSamplingRadius D l
  let K := preparedParentCarryKernel d w
  have h2 : ∀ ω q, K.symbol 1 (jetQuadraticLabels ω) q = 0 := by
    intro ω q
    unfold JetKernel.symbol
    simp only [show K.value 2 = 0 from carryKernel_quadratic_zero d w,
      Pi.zero_apply, zero_mul, tsum_zero, mul_zero, Finset.sum_const_zero]
  have h4 : K.symbol 3 id 0 = 0 := by
    have hd : 0 < d := chartCellSamplingRadius_pos D l
    have hπ : 2 * d < Real.pi := by
      have h := chartCellSamplingRadius_lt D l
      change _ < Real.pi / 2 at h
      dsimp only [d]
      linarith only [h]
    have h := preparedParentCarryKernel_symbol d hd hπ w (0 : Fin 4 → Momentum)
      (by simpa [momentumNorm] using hd.le) (by simpa [momentumNorm] using hd.le)
    change K.symbol 3 id 0 = _ at h
    rw [h]
    simp [preparedParentCarryTransport, preparedParentCarryPhase, chartCellMomentum]
  change (fun ω => K.symbol 1 (jetQuadraticLabels ω) 0 / (s : ℂ),
    (fun ω i => deriv (fun t : ℝ => K.symbol 1 (jetQuadraticLabels ω)
      (fun _ => t • jetMomentumBasis i)) 0), K.symbol 3 id 0) = 0
  simp only [h2, zero_div, deriv_const, h4]
  rfl

private theorem freshCut_local_endpoint (D : InfraredShellData) (l : ℕ)
    {κ b s : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) (w : ℂ)
    (hF : (preparedParentCarryKernel (chartCellSamplingRadius D l) w).FiniteAt κ b s) :
    jetFlowLocalEncode ((preparedParentPrintedQuarticKernel D l w).localReadout s) =
      jetFlowLocalEncode ((jetLocalQuartic chartCellFermi (w / 2)).localReadout s) := by
  have hLocal : (jetLocalQuartic chartCellFermi (w / 2)).FiniteAt κ b s :=
    (jetLocalQuartic_normAt_le chartCellFermi (w / 2) κ b s hs).trans_lt ENNReal.ofReal_lt_top
  have h := hLocal.localReadout_add hF hκ hb hs
  rw [preparedParentPrintedQuarticKernel, h]
  change jetFlowLocalEncode ((jetLocalQuartic chartCellFermi (w / 2)).localReadout s) +
      jetFlowLocalEncode ((preparedParentCarryKernel (chartCellSamplingRadius D l) w).localReadout s) = _
  rw [preparedParentCarryKernel_localReadout_zero, add_zero]

/-- The all-slow part gives the same local coefficients at every
fresh cut. The other summands are exactly the fast terminal roots. -/
theorem printedFixedRatioFreshCut_fullReadout_eq_add_fast (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ cut j : ℕ,
        let S := printedFixedRatioFreshCut D a w z cut
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        let t := infraredScale D (j + 2)
        jetFlowLocalEncode (S.rawReadout D ζ j) =
          jetFlowLocalEncode ((jetLocalQuartic chartCellFermi ((w (j + 1) : ℂ) / 2)).localReadout t) +
            jetFlowLocalEncode (S.fastReadout D ζ j) := by
  obtain ⟨cap, c₁, cΓ, hc, h₁, hΓ, H⟩ := printedFixedRatioFreshCut_joinedMass D
  obtain ⟨A, p, hA, hp, HP⟩ := preparedParentCarryKernel_receiving_bound
  let κ := min cap p
  have hκ : 0 < κ := lt_min hc hp
  obtain ⟨b₁, hb₁, H⟩ := H κ hκ (min_le_left _ _)
  obtain ⟨b₂, hb₂, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max b₁ b₂
  have hb : 1 ≤ b := hb₁.trans (le_max_left _ _)
  obtain ⟨C₀, δ, hC₀, hδ, H⟩ := H b (le_max_left _ _)
  let ε := min δ (1 / (1 + c₁ / cΓ * C₀))
  refine ⟨ε, lt_min hδ (by positivity), ?_⟩
  intro η hη hηε a w z ha hw hz cut j S ζ t
  let U := S.input ζ j
  let g := S.pair (j + 1)
  let s := infraredScale D (j + 1)
  obtain ⟨hI, hMass, ⟨G⟩⟩ := H η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz cut j
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hRes : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hl := jetSharp_normalization_reserve 1 hOne
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at hl
    have hb' := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hb₂) (le_max_right b₁ b₂)
    linarith only [hl, (mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  have hSmall : (c₁ / cΓ) * (C₀ * η) ≤ 1 := by
    have H := (le_div_iff₀ (show 0 < 1 + (c₁ / cΓ) * C₀ by positivity)).mp (hηε.trans (min_le_right _ _))
    nlinarith only [H, hη]
  have hFast : (∑' i, (printedFixedRatioTerminalFast g U.term i).normAt κ b t) < ⊤ := by
    have h := normalizedFast_receivingNorm_le D (j + 1) U g G hκ.le (zero_lt_one.trans_le hb) 1
      one_ne_zero hOne hRes (show 0 ≤ C₀ * η by positivity) hSmall hMass
    let K (i : PrintedFastIx U.Ix) := ((U.contract g).term (.inr i)).normalize 1
    have he : printedFixedRatioTerminalFast g U.term = K := by funext i; cases i <;> rfl
    rw [he]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hSlow : (∑' i, (U.term i).normAt κ b t) < ⊤ := by
    have hs : 0 < s := G.scale_pos
    have ht : t = s / 2 := infraredScale_succ D (j + 1)
    rw [ht]
    refine (ENNReal.tsum_le_tsum (fun i => ((U.term i).normAt_half_le_pretrimNorm κ b s hκ.le hs.le).trans
      (((U.term i).pretrimNorm_le_twice_normAt κ b s (zero_lt_one.trans_le hb) hs).trans
        (mul_le_mul_right (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hs.le) 2)))).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hMass.trans_lt ENNReal.ofReal_lt_top)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  change jetFlowLocalEncode ((JetKernel.tsum (U.contract g).term).localReadout t) = _
  have hSlowReadout : jetFlowLocalEncode ((JetKernel.tsum U.term).localReadout t) =
      jetFlowLocalEncode ((S.fresh (j + 1)).localReadout t) :=
    carryCut_slow_local (S.inherit ζ j) (S.fresh (j + 1)) hκ hb ht hI hSlow
  rw [carryCut_split_local U g hκ hb ht hSlow hFast, hSlowReadout]
  apply congrArg (fun u : JetFlowLocalVector => u + jetFlowLocalEncode (S.fastReadout D ζ j))
  by_cases h : j + 1 < cut
  · simp only [S, printedFixedRatioFreshCut, ite_eq_left h]
  · have hFin : (preparedParentCarryKernel (chartCellSamplingRadius D (j + 1)) (w (j + 1))).FiniteAt κ b t := by
      let K := preparedParentCarryKernel (chartCellSamplingRadius D (j + 1)) (w (j + 1))
      have h := HP D (j + 1) (j + 1) (Nat.succ_pos j) le_rfl b (w (j + 1))
      have hk : K.normAt κ b s < ⊤ := (JetKernel.normAt_le_of_spatialWeight_le K G.scale_pos.le
        (min_le_right _ _)).trans_lt (h.trans_lt ENNReal.ofReal_lt_top)
      rw [show t = s / 2 from infraredScale_succ D (j + 1)]
      exact (K.normAt_half_le_pretrimNorm κ b s hκ.le G.scale_pos.le).trans_lt
        ((K.pretrimNorm_le_twice_normAt κ b s (zero_lt_one.trans_le hb) G.scale_pos).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hk))
    simpa only [S, printedFixedRatioFreshCut, ite_eq_right h] using
      freshCut_local_endpoint D (j + 1) hκ (zero_lt_one.trans_le hb) ht (w (j + 1)) hFin

end TiltedIsing.Impl.Reference.GMT17Printed
