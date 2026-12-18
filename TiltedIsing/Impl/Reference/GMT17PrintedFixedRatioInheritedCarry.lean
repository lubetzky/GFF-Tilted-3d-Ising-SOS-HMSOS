-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInduction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.O4ReferenceLaterShellSampledFirstBudget
import Mathlib.Tactic

/-! # The negative carry on the actual fast receiving addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem normalizedFast_receivingNorm_le
    (D : InfraredShellData) (l : ℕ) (U : KernelRoots chartCellFermi)
    (g : JetKernelOneStepPairingData chartCellFermi) {κ b c₁ cΓ x : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hne : ζ ≠ 0) (hguard : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hmass : (∑' i, wickJoinedNormAt (U.term i) κ b (infraredScale D l)) ≤ ENNReal.ofReal x) :
    let O := U.contract g
    let K (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize ζ
    let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
    (∑' i, (K i).normAt κ b (infraredScale D (l + 1))) ≤ ENNReal.ofReal ((L + 2) * x) := by
  intro O K L
  have ht : 0 < infraredScale D (l + 1) := div_pos D.dStar.property (by positivity)
  have hs := S.scale_pos
  have hpre := joinedContract_pretrimMass U g S hκ hb ζ hne hguard hreserve hx hmass hsmall
  calc
    _ ≤ ∑' i, (wickJoinedReweight (K i) κ (infraredScale D l)).pretrimNorm κ b (infraredScale D l) := by
      apply ENNReal.tsum_le_tsum
      intro i
      refine (wickNormAt_le_joinedNormAt (K i) κ b _ hκ ht.le).trans ?_
      rw [infraredScale_succ D l]
      exact wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b _ hκ hs
    _ ≤ _ := hpre.trans (ENNReal.ofReal_le_ofReal (by
      change L * x + 2 * (c₁ / cΓ) * x ^ 2 ≤ (L + 2) * x
      nlinarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2 * x by positivity)]))

/-- At every receiver strictly after shell one, the actual normalized
fast outputs have a linear mass bound. The signed inherited carry is
formed from the collapse of each such output and has a separate bound
with one receiving radius. This uses the prescribed outgoing ratio and
does not relate the collapsed coefficients to the next fresh quartic. -/
theorem printedPreparedInheritedCarry_receivingMass (D : InfraredShellData) :
    ∃ μ b ε A B : ℝ, 0 < μ ∧ 1 ≤ b ∧ 0 < ε ∧ 0 < A ∧ 0 < B ∧
      ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
        0 ≤ η → η ≤ ε → |a| ≤ η → z 0 = 0 →
        (∀ i, |w i| ≤ η) → (∀ i, |z i| ≤ 1 / 96) →
        let l := j + 1
        let t := infraredScale D (l + 1)
        let h : ShellHistory l := fun i => (w i, z i)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory h)
        let R := printedPreparedReceivingRoots D a w z j
        let U := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        let O := U.contract g
        let K (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize (1 + (z (l + 1) : ℂ))
        let M (i : PrintedFastIx U.Ix) := preparedParentInheritedQuarticMark D (l + 1) (K i)
        (∑' i, (K i).normAt μ b t) ≤ ENNReal.ofReal (A * η) ∧
        (∑' i, wickJoinedNormAt (M i) μ b t) ≤ ENNReal.ofReal (B * η * radius (l + 1)) ∧
        ∀ i : PrintedFastIx U.Ix,
          let P := printedPreparedReceivingRoots D a w z (j + 1)
          P.term (.inr i) =
            ((((chartTwoStartUnitCandidate D).rem (l + 1) (K i)).add
              (printedPreparedQuadraticCorrection D (l + 1) (K i))).add (M i)) := by
  obtain ⟨κ, b, C, r, c₁, cΓ, hκ, hb, hC, hr, _, hc₁, hcΓ, hreserve, HM⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl D
  obtain ⟨cap, Dq, hcap, hDq, Hq⟩ := inheritedQuarticMark_joinedMass_of_rawMass
  let μ := min κ cap
  have hμ : 0 < μ := lt_min hκ hcap
  let ratio := c₁ / cΓ
  let ε := min r (1 / (1 + ratio * C))
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let A := (L + 2) * C
  let B := Dq * A
  have hratio : 0 < ratio := div_pos hc₁ hcΓ
  have hε : 0 < ε := lt_min hr (by positivity)
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hA : 0 < A := mul_pos (add_pos_of_nonneg_of_pos (by dsimp only [L]; positivity) (by norm_num)) hC
  refine ⟨μ, b, ε, A, B, hμ, hb, hε, hA, mul_pos hDq hA, ?_⟩
  intro a w z η j hη hηε ha hz₀ hw hz l t h g R U O K M
  have hsmall : ratio * (C * η) ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 1 + ratio * C)).mp
      (hηε.trans (min_le_right _ _))
    nlinarith only [H, hη]
  obtain ⟨hJoined, _, ⟨S⟩, _⟩ := HM η hη (hηε.trans (min_le_left _ _)) a w z ha hz₀ hw hz j
  let ζ := 1 + (z (l + 1) : ℂ)
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz (l + 1)
  have hne : ζ ≠ 0 := by
    intro hzero
    rw [hzero] at hζ
    norm_num at hζ
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hK : (∑' i, (K i).normAt μ b t) ≤ ENNReal.ofReal (A * η) := by
    have H := normalizedFast_receivingNorm_le D l U g S hκ.le (zero_lt_one.trans_le hb)
      ζ hne hζ (hreserve ζ hζ) (by positivity) hsmall hJoined
    change (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal ((L + 2) * (C * η)) at H
    have hAeq : (L + 2) * (C * η) = A * η := by dsimp only [A]; ring
    rw [hAeq] at H
    exact (ENNReal.tsum_le_tsum (fun i => JetKernel.normAt_le_of_spatialWeight_le (K i)
      ht.le (min_le_left _ _))).trans H
  refine ⟨hK, ?_, ?_⟩
  · have Hr := Hq hμ.le (min_le_right _ _) D (l + 1) (by omega) b hb K
      (hK.trans_lt ENNReal.ofReal_lt_top)
    refine Hr.trans ((mul_le_mul_right hK _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by unfold radius; positivity)]
    congr 1
    dsimp only [B]
    ring
  · intro i P
    change ((((chartTwoStartUnitCandidate D).rem (l + 1) (K i)).add (M i)).add
      (printedPreparedQuadraticCorrection D (l + 1) (K i))) = _
    apply JetKernel.ext_value
    funext n α x
    simp only [JetKernel.add]
    ac_rfl

end TiltedIsing.Impl.Reference.GMT17Printed
