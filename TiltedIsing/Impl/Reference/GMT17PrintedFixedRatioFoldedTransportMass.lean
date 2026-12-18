-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionCut
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedCarry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Normal mass for the original folded Taylor addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The ordinary incoming and raw output series are normally summable.
The same shell control bounds the fast normalized outputs before their
receiving subtraction. The radius and degree reserve are fixed before
the prescribed histories, cuts and depth (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioFoldedTransportMass_uniform (E : InfraredShellData)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ κ b A ε c₁ cΓ : ℝ, 0 < κ ∧ κ ≤ cap ∧ 1 ≤ b ∧ 0 < A ∧ 0 < ε ∧ 0 < c₁ ∧ 0 < cΓ ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1) ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε → ∀ (w z : ℕ → ℝ),
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) → ∀ (line cut j : ℕ),
          let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          let s := infraredScale E (j + 1)
          let t := infraredScale E (j + 2)
          let V := S.input ζ j
          let g := S.pair (j + 1)
          let O := V.contract g
          let K (i : PrintedFastIx V.Ix) := (O.term (.inr i)).normalize (ζ (j + 2))
          (∀ i, ((S.inherit ζ j).term i).IsIrrelevant) ∧
          Nonempty (JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
          (c₁ / cΓ) * (A * η) ≤ 1 ∧
          (∑' i, (V.term i).normAt κ b s) ≤ ENNReal.ofReal (A * η) ∧
          (∑' i, (O.term i).normAt κ b t) < ⊤ ∧
          (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) < ⊤ := by
  obtain ⟨p, c₁, cΓ, hp, hc₁, hcΓ, H⟩ := printedFixedRatioFoldedProjectionCut_joinedMass E
  let κ := min cap p
  have hκ : 0 < κ := lt_min hcap hp
  obtain ⟨b₀, hb₀, H⟩ := H κ hκ (min_le_right _ _)
  obtain ⟨bG, hbG, hG, _⟩ := jetFlow_choose_degree 1 cΓ
  let b := max b₀ bG
  have hb : 1 ≤ b := hb₀.trans (le_max_left _ _)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨A, ε, hA, hε, H⟩ := H b (le_max_left _ _)
  let lam := c₁ / cΓ
  have hlam : 0 < lam := div_pos hc₁ hcΓ
  have hRes (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hb' := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      (le_max_right b₀ bG)
    have h := jetSharp_normalization_reserve ζ hζ
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at h
    linarith only [h, (mul_le_mul_of_nonneg_left hb' (by norm_num : 0 ≤ (4 : ℝ))).trans hG]
  refine ⟨κ, b, A, min ε (lam * A)⁻¹, c₁, cΓ, hκ, min_le_left _ _, hb, hA,
    lt_min hε (inv_pos.mpr (mul_pos hlam hA)), hc₁, hcΓ, hRes, ?_⟩
  intro η hη hηε w z hw hz line cut j S ζ s t V g O K
  obtain ⟨hI, hMass, ⟨P⟩⟩ :=
    H η hη (hηε.trans (min_le_left _ _)) 0 w z (by simpa using hη) hw hz false 1 line cut j
  have ht : 0 < t := div_pos E.dStar.property (by positivity)
  have hx : 0 ≤ A * η := mul_nonneg hA.le hη
  have hSmall : (c₁ / cΓ) * (A * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hηε.trans (min_le_right _ _)) (mul_pos hlam hA).le
    rw [mul_inv_cancel₀ (mul_pos hlam hA).ne'] at h
    simpa only [mul_assoc, lam] using h
  have hIn : (∑' i, (V.term i).normAt κ b s) ≤ ENNReal.ofReal (A * η) :=
    (ENNReal.tsum_le_tsum fun i => wickNormAt_le_joinedNormAt (V.term i) κ b s hκ.le P.scale_pos.le).trans hMass
  refine ⟨hI, ⟨P⟩, hSmall, hIn, ?_, ?_⟩
  · let F (i : PrintedFastIx V.Ix) := O.term (.inr i)
    have h1 : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
    have hFast : (∑' i, (F i).normAt κ b t) < ⊤ := by
      have hN := normalizedFast_receivingNorm_le E (j + 1) V g P hκ.le hb' 1 one_ne_zero h1
        (hRes 1 h1) hx hSmall hMass
      have hEq (i : PrintedFastIx V.Ix) : (F i).normalize 1 = F i := by
        apply JetKernel.ext_value
        funext n a x
        simp [JetKernel.normalize]
      change (∑' i : PrintedFastIx V.Ix, ((F i).normalize 1).normAt κ b t) ≤ _ at hN
      simp only [hEq] at hN
      exact hN.trans_lt ENNReal.ofReal_lt_top
    have hSlow : (∑' i, (V.term i).normAt κ b t) < ⊤ := by
      rw [show t = s / 2 from infraredScale_succ E (j + 1)]
      refine (ENNReal.tsum_le_tsum (fun i => ((V.term i).normAt_half_le_pretrimNorm κ b s
        hκ.le P.scale_pos.le).trans ((V.term i).pretrimNorm_le_twice_normAt κ b s hb' P.scale_pos))).trans_lt ?_
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hIn.trans_lt ENNReal.ofReal_lt_top)
    change (∑' i : V.Ix ⊕ PrintedFastIx V.Ix, (O.term i).normAt κ b t) < ⊤
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hSlow, hFast⟩
  · have hz' (k : ℕ) : ‖ζ k - 1‖ ≤ 1 / 96 := by
      simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz k
    have hn : ζ (j + 2) ≠ 0 := by
      intro h
      have h' := hz' (j + 2)
      rw [h] at h'
      norm_num at h'
    exact (joinedContract_pretrimMass V g P hκ.le hb' _ hn (hz' _) (hRes _ (hz' _))
      hx hMass hSmall).trans_lt ENNReal.ofReal_lt_top

end TiltedIsing.Impl.Reference.GMT17Printed
