-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionSuffixFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFullReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFastTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSlow
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalReadout
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Ordinary raw outputs of the folded projection cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The slow portion of each folded projection cut has the same readout,
given by the shared fresh insertion. Every inherited all-slow root is
irrelevant on the outgoing scale. -/
theorem printedFixedRatioFoldedProjectionCut_rawReadout_split (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (carry : Bool) (fresh line cut d : ℕ),
        let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line cut
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let t := infraredScale D (d + 2)
        jetFlowLocalEncode (S.rawReadout D ζ d) =
          jetFlowLocalEncode ((S.fresh (d + 1)).localReadout t) +
            jetFlowLocalEncode (S.fastReadout D ζ d) := by
  obtain ⟨cap, c₁, cΓ, hc, hc₁, hcΓ, H⟩ := printedFixedRatioFoldedProjectionCut_joinedMass D
  obtain ⟨b₀, hb₀, H⟩ := H cap hc le_rfl
  obtain ⟨bG, hbG, hG, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max b₀ bG
  have hb : 1 ≤ b := hb₀.trans (le_max_left _ _)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨A, ε, hA, hε, H⟩ := H b (le_max_left _ _)
  let lam := c₁ / cΓ
  have hlam : 0 < lam := div_pos hc₁ hcΓ
  refine ⟨min ε (lam * A)⁻¹, lt_min hε (inv_pos.mpr (mul_pos hlam hA)), ?_⟩
  intro η hη hηε a w z ha hw hz carry fresh line cut d S ζ t
  obtain ⟨hI, hMass, ⟨G⟩⟩ := H η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz carry fresh line cut d
  let U := S.input ζ d
  let g := S.pair (d + 1)
  let s := infraredScale D (d + 1)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hRes : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      (le_max_right b₀ bG)
    have h' := jetSharp_normalization_reserve 1 hOne
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at h'
    linarith only [h', (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (4 : ℝ))).trans hG]
  have hSmall : (c₁ / cΓ) * (A * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hηε.trans (min_le_right _ _)) (mul_pos hlam hA).le
    rw [mul_inv_cancel₀ (mul_pos hlam hA).ne'] at h
    simpa only [mul_assoc, lam] using h
  have hFast : (∑' i, (printedFixedRatioTerminalFast g U.term i).normAt cap b t) < ⊤ := by
    have h := normalizedFast_receivingNorm_le D (d + 1) U g G hc.le hb' 1 one_ne_zero hOne
      hRes (mul_nonneg hA.le hη) hSmall hMass
    have he : printedFixedRatioTerminalFast g U.term =
        fun i : PrintedFastIx U.Ix => ((U.contract g).term (.inr i)).normalize 1 := by
      funext i
      cases i <;> rfl
    rw [he]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hSlow : (∑' i, (U.term i).normAt cap b t) < ⊤ := by
    rw [show t = s / 2 from infraredScale_succ D (d + 1)]
    refine (ENNReal.tsum_le_tsum (fun i => ((U.term i).normAt_half_le_pretrimNorm cap b s hc.le hs.le).trans
      (((U.term i).pretrimNorm_le_twice_normAt cap b s (zero_lt_one.trans_le hb) hs).trans
        (mul_le_mul_right (wickNormAt_le_joinedNormAt _ _ _ _ hc.le hs.le) 2)))).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hMass.trans_lt ENNReal.ofReal_lt_top)
  change jetFlowLocalEncode ((JetKernel.tsum (U.contract g).term).localReadout t) = _
  have hSlowRead : jetFlowLocalEncode ((JetKernel.tsum U.term).localReadout t) =
      jetFlowLocalEncode ((S.fresh (d + 1)).localReadout t) :=
    carryCut_slow_local (S.inherit ζ d) (S.fresh (d + 1)) hc hb ht hI hSlow
  rw [carryCut_split_local U g hc hb ht hSlow hFast, hSlowRead]
  rfl

/-- At any observation after the projection birth, the aligned fast families
give the two cut readouts with their original address enumerations. -/
theorem printedFixedRatioFoldedProjectionCut_sides_fastReadout
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line j d : ℕ) (hj : j < d) :
    let l := d + 1
    let t := infraredScale D l / 2
    let R := printedFixedRatioFoldedProjectionCut_sides D a w z carry fresh line j l
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let g := (printedFixedRatioFoldedLineCut D a w z fresh line).pair l
    let S (cut : ℕ) := printedFixedRatioFoldedProjectionCut D a w z carry fresh line cut
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout t =
      (S (j + 2)).fastReadout D ζ d ∧
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout t =
      (S (j + 3)).fastReadout D ζ d := by
  intro l t R ζ g S
  let X := (S (j + 2)).input ζ d
  let Y := (S (j + 3)).input ζ d
  let e : X.Ix = Y.Ix := congrArg (fun I : Type => Unit ⊕ I)
    ((S (j + 2)).inherit_index_eq (S (j + 3)) rfl ζ d)
  have hLeft : R.2.1 = X.term := by
    simp only [R, l, X, S, ζ, printedFixedRatioFoldedProjectionCut_sides, PrintedFixedRatioSchedule.sides,
      Nat.succ_sub_one]
  have hRight : R.2.2 = Y.term ∘ Equiv.cast e := by
    simp only [R, l, Y, S, ζ, printedFixedRatioFoldedProjectionCut_sides, PrintedFixedRatioSchedule.sides,
      Nat.succ_sub_one]
  have ht : t = infraredScale D (d + 2) := (infraredScale_succ D l).symm
  constructor
  · rw [hLeft, ht]
    rfl
  · rw [ht]
    calc
      _ = (JetKernel.tsum (printedFixedRatioTerminalFast g (Y.term ∘ Equiv.cast e))).localReadout
          (infraredScale D (d + 2)) :=
        congrArg (fun f : X.Ix → JetKernel chartCellFermi =>
          (JetKernel.tsum (printedFixedRatioTerminalFast g f)).localReadout
            (infraredScale D (d + 2))) hRight
      _ = _ := congrArg (fun K : JetKernel chartCellFermi => K.localReadout (infraredScale D (d + 2)))
        (terminalFast_tsum_equiv X Y e g)

end TiltedIsing.Impl.Reference.GMT17Printed
