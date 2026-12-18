-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioScheduleMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentHighPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
import Mathlib.Tactic

/-! # Higher-degree mass of the actual ordered receiving schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem schedule_branch_pretrim_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ x : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hres : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    {I : Type} (U : I → JetKernel p) (hx : 0 ≤ x)
    (hU : (∑' i, wickJoinedNormAt (U i) κ b s) ≤ ENNReal.ofReal x)
    (hSmall : (c₁ / cΓ) * x ≤ 1) :
    let K (a : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)) :=
      ((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1 (fun i => U (a.2.2 i))).smul
        ((Nat.factorial (a.1 + 2) : ℂ)⁻¹)).normalize ζ
    (∑' a, (wickJoinedReweight (K a) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  intro K
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg S.line_pos.le S.gram_pos.le
  have hfin i : wickJoinedNormAt (U i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  rw [ENNReal.tsum_sigma']
  apply le_trans _ (jetBranchingSeries_le lam x hlam hx hSmall)
  apply ENNReal.tsum_le_tsum
  intro r
  let q := 4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  calc
    _ ≤ ∑' f : Fin (r + 2) → I, ENNReal.ofReal q * ∏ i, wickJoinedNormAt (U (f i)) κ b s := by
      apply ENNReal.tsum_le_tsum
      intro f
      simpa only [q, K, lam, show r + 1 + 1 = r + 2 by omega,
        show r + 2 - 1 = r + 1 by omega] using
        (joinedBranch_pretrimMass S hb hκ ζ (r := r + 1) (by omega) hζ hres
          (fun i => U (f i)) (fun i => hfin (f i)))
    _ = ENNReal.ofReal q * (∑' i, wickJoinedNormAt (U i) κ b s) ^ (r + 2) := by
      rw [ENNReal.tsum_mul_left, TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod (r + 2)
        (fun _ => I) (fun _ i => wickJoinedNormAt (U i) κ b s)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
      dsimp only [q]
      rw [show (1 / 2 : ℝ) ^ (r + 2) = ((2 : ℝ) ^ (r + 2))⁻¹ by rw [one_div, inv_pow]]
      exact mul_le_mul_right (pow_le_pow_left' hU _) _

/-- Only the high-field input contributes to a high-field unary
output. Branching uses two ordinary activities on the same mixed
input. This estimate applies to every line and fresh cut of the
schedule. -/
theorem PrintedFixedRatioSchedule.higherDegree_receiving_le_of_localBounds
    (D : InfraredShellData) (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ)
    {κ b c₁ cΓ x y : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hSmall : (c₁ / cΓ) * x ≤ 1)
    (hG : JetKernelTreeShellControl (S.pair (j + 1)) (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D (j + 1)) c₁ cΓ)
    (hζ : ‖ζ (j + 2) - 1‖ ≤ 1 / 96)
    (hRes : 1 / Real.sqrt (2 * ‖ζ (j + 2)‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hI : ∀ i, ((S.inherit ζ j).term i).IsIrrelevant)
    (hPrep : ∀ K, chartHigherDegree (S.prepare (j + 2) K) = chartHigherDegree K) :
    let s := infraredScale D (j + 1)
    let t := infraredScale D (j + 2)
    let R := S.inherit ζ j
    let U := S.input ζ j
    (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x →
    (∑' i, wickJoinedNormAt (chartHigherDegree (U.term i)) κ b s) ≤ ENNReal.ofReal y →
    (∑' i, wickJoinedNormAt (chartHigherDegree ((S.inherit ζ (j + 1)).term i)) κ b t) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
        4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * y + 2 * (c₁ / cΓ) * x ^ 2) := by
  intro s t R U hU hHigh
  let z := ζ (j + 2)
  let g := S.pair (j + 1)
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let lam := c₁ / cΓ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]; positivity
  have hlam : 0 ≤ lam := div_nonneg hG.line_pos.le hG.gram_pos.le
  have hne : z ≠ 0 := by
    intro h
    change ‖z - 1‖ ≤ _ at hζ
    norm_num [h] at hζ
  have ht : t = s / 2 := infraredScale_succ D (j + 1)
  have hR : (∑' i, wickJoinedNormAt (chartHigherDegree (R.term i)) κ b s) ≤ ENNReal.ofReal y :=
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i => (Sum.inr i : U.Ix))
      Sum.inr_injective (fun i => wickJoinedNormAt (chartHigherDegree (U.term i)) κ b s)).trans hHigh
  let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
  let V := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
  let K (i : A) := (JetKernel.oneStepCanonicalSelf g i.1 (U.term i.2)).normalize z
  let J (i : V) := ((JetKernel.oneStepColorContraction g (i.1 + 2) i.2.1 (U.term ∘ i.2.2)).smul
    ((Nat.factorial (i.1 + 2) : ℂ)⁻¹)).normalize z
  have hslow : (∑' i, wickJoinedNormAt (chartHigherDegree ((R.term i).normalize z)) κ b t) ≤
      ENNReal.ofReal (c * y) := by
    simp_rw [mixedMark_high_normalize, ht]
    rw [ENNReal.ofReal_mul hc]
    refine (ENNReal.tsum_le_tsum (fun i => wickJoinedNormAt_irrelevant_carry_bound
      (mixedMark_high_irrelevant (R.term i)) z hζ κ b s hκ hb.le hG.scale_pos)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hR _
  have hself : (∑' i, wickJoinedNormAt (chartHigherDegree (K i)) κ b t) ≤ ENNReal.ofReal (L * y) := by
    have h := mixedMark_self_joinedPretrim_le hG hκ hb z hζ hRes
      (fun i => chartHigherDegree (U.term i)) hHigh
    refine (ENNReal.tsum_le_tsum (fun i : A => ?_)).trans h
    dsimp only [K]
    rw [mixedMark_high_unary_eq, ht]
    exact mixedMark_high_half_le _ hκ hG.scale_pos
  have hbranch : (∑' i, wickJoinedNormAt (chartHigherDegree (J i)) κ b t) ≤ ENNReal.ofReal (2 * lam * x ^ 2) := by
    have h := schedule_branch_pretrim_le hG hκ hb z hne hRes U.term hx hU hSmall
    refine (ENNReal.tsum_le_tsum (fun i : V => ?_)).trans h
    rw [ht]
    exact mixedMark_high_half_le (J i) hκ hG.scale_pos
  change (∑' i : R.Ix ⊕ A ⊕ V, _) ≤ _
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have hSplit :
      (fun i : A ⊕ V => wickJoinedNormAt
        (chartHigherDegree ((S.inherit ζ (j + 1)).term (.inr i))) κ b t) =
        Sum.elim (fun i => wickJoinedNormAt (chartHigherDegree (K i)) κ b t)
          (fun i => wickJoinedNormAt (chartHigherDegree (J i)) κ b t) := by
    funext i
    rcases i with i | i
    · change wickJoinedNormAt (chartHigherDegree (S.prepare (j + 2) (K i))) κ b t = _
      rw [hPrep]
      rfl
    · change wickJoinedNormAt (chartHigherDegree (S.prepare (j + 2) (J i))) κ b t = _
      rw [hPrep]
      rfl
  have hSum := congrArg (fun f : A ⊕ V → ENNReal => ∑' i, f i) hSplit
  change _ + (∑' i : A ⊕ V, wickJoinedNormAt
    (chartHigherDegree ((S.inherit ζ (j + 1)).term (.inr i))) κ b t) ≤ _
  rw [hSum, ENNReal.summable.tsum_sum ENNReal.summable]
  exact (add_le_add hslow (add_le_add hself hbranch)).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity : 0 ≤ 2 * lam * x ^ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring)

end TiltedIsing.Impl.Reference.GMT17Printed
