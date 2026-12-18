-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutEndpoints
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryMask
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedCarry
import all TiltedIsing.Impl.RG.CoefficientRgOrdinarySignedBetaRoot
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # All-slow terms of the inherited-carry comparison -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem carryMaskRoots_irrelevant (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ)
    (keep : ℕ → Bool) (d : ℕ) :
    ∀ i : (printedFixedRatioCarryMaskRoots D a w z keep d).Ix,
      ((printedFixedRatioCarryMaskRoots D a w z keep d).term i).IsIrrelevant := by
  induction d with
  | zero =>
    intro i
    let K := ((printedPreparedTopOutput D a).term i).normalize (1 + (z 1 : ℂ))
    change (printedPreparedReceivingRepresentative D 1 K).IsIrrelevant
    exact (((chartTwoStartUnitCandidate D).rem_isIrrelevant 1 K).add
      (@JetKernel.trim_isIrrelevant chartCellSampler _ _ D 1)).add
      (printedPreparedQuadraticCorrection_irrelevant D 1 K)
  | succ d ih =>
    intro i
    rcases i with i | i
    · exact (ih i).normalize _
    · change (printedFixedRatioCarryMaskPrepare D keep (d + 2) _).IsIrrelevant
      rw [← carryMaskPrepare_eq]
      exact (((chartTwoStartUnitCandidate D).rem_isIrrelevant (d + 2) _).add
        (@JetKernel.trim_isIrrelevant chartCellSampler _ _ D _)).add (carryMaskCorrect_irrelevant D keep _ _)

private theorem normalize_one_kernel (K : JetKernel chartCellFermi) : K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize, JetKernel.smul]

private theorem carryCut_split_local (U : KernelRoots chartCellFermi)
    (g : JetKernelOneStepPairingData chartCellFermi) {κ b t : ℝ}
    (hκ : 0 < κ) (hb : 1 ≤ b) (ht : 0 < t)
    (hU : (∑' i, (U.term i).normAt κ b t) < ⊤)
    (hF : (∑' i, (printedFixedRatioTerminalFast g U.term i).normAt κ b t) < ⊤) :
    jetFlowLocalEncode ((JetKernel.tsum (U.contract g).term).localReadout t) =
      jetFlowLocalEncode ((JetKernel.tsum U.term).localReadout t) +
        jetFlowLocalEncode ((JetKernel.tsum (printedFixedRatioTerminalFast g U.term)).localReadout t) := by
  let F := printedFixedRatioTerminalFast g U.term
  have he : (U.contract g).term = Sum.elim U.term F := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · exact (normalize_one_kernel _).symm
    · exact (normalize_one_kernel _).symm
  have ho : (∑' i, ((U.contract g).term i).normAt κ b t) < ⊤ := by
    rw [he]
    change (∑' i : U.Ix ⊕ PrintedFastIx U.Ix, (Sum.elim U.term F i).normAt κ b t) < ⊤
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hU, hF⟩
  obtain ⟨h₁, H₁⟩ := signedLocalReadout_tsum_of_normAt U.term κ b t hκ hb ht hU
  obtain ⟨h₂, H₂⟩ := signedLocalReadout_tsum_of_normAt F κ b t hκ hb ht hF
  obtain ⟨_, H₀⟩ := signedLocalReadout_tsum_of_normAt (U.contract g).term κ b t hκ hb ht ho
  rw [← H₀, ← H₁, ← H₂, he]
  exact h₁.of_norm.tsum_sum h₂.of_norm

private theorem carryCut_slow_local (R : KernelRoots chartCellFermi) (B : JetKernel chartCellFermi)
    {κ b t : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) (ht : 0 < t)
    (hR : ∀ i, (R.term i).IsIrrelevant)
    (hU : (∑' i, (((R.insert B).term) i).normAt κ b t) < ⊤) :
    jetFlowLocalEncode ((JetKernel.tsum (R.insert B).term).localReadout t) =
      jetFlowLocalEncode (B.localReadout t) := by
  let U := R.insert B
  obtain ⟨hAbs, H⟩ := signedLocalReadout_tsum_of_normAt U.term κ b t hκ hb ht hU
  have h0 (i : R.Ix) : jetFlowLocalEncode ((U.term (.inr i)).localReadout t) = 0 := by
    have hi : (R.term i).FiniteAt κ b t := (ENNReal.le_tsum
      (f := fun v => (U.term v).normAt κ b t) (.inr i)).trans_lt hU
    rw [show U.term (.inr i) = R.term i from rfl, (hR i).localReadout_eq_zero hi hκ (zero_lt_one.trans_le hb) ht]
    rfl
  rw [← H]
  change (∑' i : Unit ⊕ R.Ix, jetFlowLocalEncode ((U.term i).localReadout t)) =
    jetFlowLocalEncode (B.localReadout t)
  rw [(hAbs.of_norm.comp_injective Sum.inl_injective).tsum_sum
    (hAbs.of_norm.comp_injective Sum.inr_injective)]
  simp only [h0, tsum_zero, add_zero, tsum_fintype, Fintype.sum_unique]
  rfl

/-- The all-slow inherited kernels contribute zero to every local
readout. The only all-slow contribution is the same fresh quartic
insertion at every cut. -/
theorem printedFixedRatioCarryCut_fullReadout_eq_add_fast (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ cut d : ℕ,
        let P := printedFixedRatioSchedule D a w z
        let C := printedFixedRatioCenteredCarrySchedule D a w z
        let S := C.mixed P cut
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let t := infraredScale D (d + 2)
        let O := (S.input ζ d).contract (S.pair (d + 1))
        jetFlowLocalEncode ((JetKernel.tsum O.term).localReadout t) =
          jetFlowLocalEncode ((P.fresh (d + 1)).localReadout t) +
            jetFlowLocalEncode (printedFixedRatioCarryCutFastReadout D a w z cut d) := by
  obtain ⟨cap, c₁, cΓ, hc, h₁, hΓ, H⟩ := printedFixedRatioCarryMaskRoots_joinedMass D
  let κ := cap
  obtain ⟨b₁, hb₁, H⟩ := H κ hc le_rfl
  obtain ⟨b₂, hb₂, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max b₁ b₂
  have hb : 1 ≤ b := hb₁.trans (le_max_left _ _)
  obtain ⟨C₀, δ, hC₀, hδ, _, H⟩ := H b (le_max_left _ _)
  let ε := min δ (1 / (1 + c₁ / cΓ * C₀))
  refine ⟨ε, lt_min hδ (by positivity), ?_⟩
  intro η hη hηε a w z ha hw hz cut d P C S ζ t O
  let keep (l : ℕ) : Bool := decide (cut ≤ l)
  let R := printedFixedRatioCarryMaskRoots D a w z keep d
  let U := R.insert (P.fresh (d + 1))
  let g := printedFixedRatioReceivingPair D w z (d + 1)
  let s := infraredScale D (d + 1)
  have hU : S.input ζ d = U := carryCut_input_eq_mask D a w z cut d
  have hg : S.pair (d + 1) = g := by
    simp only [S, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
      printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self, g]
  obtain ⟨hMass, ⟨hG⟩⟩ := H η hη (hηε.trans (min_le_left _ _)) a w z ha hw hz keep d
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hRes : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hl := jetSharp_normalization_reserve 1 hOne
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at hl
    have hb' := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hb₂) (le_max_right b₁ b₂)
    linarith only [hl, (mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  have hSmall : (c₁ / cΓ) * (C₀ * η) ≤ 1 := by
    have H := (le_div_iff₀ (show 0 < 1 + (c₁ / cΓ) * C₀ by positivity)).mp (hηε.trans (min_le_right _ _))
    nlinarith only [H, hη]
  have hF : (∑' i, (printedFixedRatioTerminalFast g U.term i).normAt κ b t) < ⊤ := by
    have hh := normalizedFast_receivingNorm_le D (d + 1) U g hG hc.le (zero_lt_one.trans_le hb) 1
      one_ne_zero hOne hRes (show 0 ≤ C₀ * η by positivity) hSmall hMass
    let K (i : PrintedFastIx U.Ix) := ((U.contract g).term (.inr i)).normalize 1
    have he : printedFixedRatioTerminalFast g U.term = K := by funext i; cases i <;> rfl
    rw [he]
    exact hh.trans_lt ENNReal.ofReal_lt_top
  have hU' : (∑' i, (U.term i).normAt κ b t) < ⊤ := by
    have hs : 0 < s := hG.scale_pos
    have ht : t = s / 2 := infraredScale_succ D (d + 1)
    rw [ht]
    refine (ENNReal.tsum_le_tsum (fun i => ((U.term i).normAt_half_le_pretrimNorm κ b s hc.le hs.le).trans
      (((U.term i).pretrimNorm_le_twice_normAt κ b s (zero_lt_one.trans_le hb) hs).trans
        (mul_le_mul_right (wickNormAt_le_joinedNormAt _ _ _ _ hc.le hs.le) 2)))).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hMass.trans_lt ENNReal.ofReal_lt_top)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  change jetFlowLocalEncode ((JetKernel.tsum ((S.input ζ d).contract (S.pair (d + 1))).term).localReadout t) =
    jetFlowLocalEncode ((P.fresh (d + 1)).localReadout t) +
      jetFlowLocalEncode ((JetKernel.tsum (printedFixedRatioTerminalFast (S.pair (d + 1))
        (S.input ζ d).term)).localReadout t)
  rw [hU, hg, carryCut_split_local U g hc hb ht hU' hF,
    carryCut_slow_local R (P.fresh (d + 1)) hc hb ht (carryMaskRoots_irrelevant D a w z keep d) hU']

end TiltedIsing.Impl.Reference.GMT17Printed
