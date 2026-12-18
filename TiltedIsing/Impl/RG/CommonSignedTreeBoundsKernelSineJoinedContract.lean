-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedCount
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim

import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
import Mathlib.Tactic

/-! # Joined spatial mass of the actual contracted root addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- Sum the actual shared-normalization contractions over the original
root addresses. The unary term is linear in the input joined mass,
and the branching term is quadratic. -/
theorem KernelRoots.joinedContract_contractedMass_of_shellControl {p}
    (R : KernelRoots p) (g : JetKernelOneStepPairingData p)
    {κ b s c₁ cΓ x : ℝ}
    (P : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hne : ζ ≠ 0) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hinput : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let O := R.contract g
    let A := JetKernelOneStepCanonicalSelfIndex × R.Ix
    let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → R.Ix)
    (∑' i : A ⊕ B, wickJoinedNormAt ((O.term (Sum.inr i)).normalize ζ) κ b (s / 2)) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * x +
        2 * (c₁ / cΓ) * x ^ 2) := by
  intro O A B
  let V := R.term
  have hfin i : wickJoinedNormAt (V i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hinput.trans_lt ENNReal.ofReal_lt_top)
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  let lam := c₁ / cΓ
  have hl : 0 ≤ lam := div_nonneg P.line_pos.le P.gram_pos.le
  let S (i : A) := wickJoinedNormAt ((JetKernel.oneStepCanonicalSelf g i.1 (V i.2)).normalize ζ)
    κ b (s / 2)
  let T (i : B) := wickJoinedNormAt (((JetKernel.oneStepColorContraction g (i.1 + 2) i.2.1
    (fun j => V (i.2.2 j))).smul ((Nat.factorial (i.1 + 2) : ℂ)⁻¹)).normalize ζ) κ b (s / 2)
  have hs : (∑' i, S i) ≤ ENNReal.ofReal (L * x) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
    refine (ENNReal.tsum_le_tsum (fun i => wickJoined_canonical_self_estimate_of_finite
      P hb hκ ζ hζ hreserve (V i) (hfin i))).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hinput _
  have ht : (∑' i, T i) ≤ ENNReal.ofReal (2 * lam * x ^ 2) := by
    rw [ENNReal.tsum_sigma']
    apply le_trans _ (jetBranchingSeries_le lam x hl hx hsmall)
    apply ENNReal.tsum_le_tsum
    intro r
    let Q := 4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    calc
      _ ≤ ∑' f : Fin (r + 2) → R.Ix, ENNReal.ofReal Q * ∏ i, wickJoinedNormAt (V (f i)) κ b s := by
        apply ENNReal.tsum_le_tsum
        intro f
        simpa only [Q, T, lam, show r + 1 + 1 = r + 2 by omega,
          show r + 2 - 1 = r + 1 by omega] using
          (wickJoined_canonical_branching_estimate_of_finite P hb hκ ζ
          (r := r + 1) (by omega) hne hreserve (fun i => V (f i)) (fun i => hfin (f i)))
      _ = ENNReal.ofReal Q * (∑' i, wickJoinedNormAt (V i) κ b s) ^ (r + 2) := by
        rw [ENNReal.tsum_mul_left,
          TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod (r + 2) (fun _ => R.Ix)
            (fun _ i => wickJoinedNormAt (V i) κ b s)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
        dsimp only [Q]
        rw [show (1 / 2 : ℝ) ^ (r + 2) = ((2 : ℝ) ^ (r + 2))⁻¹ by rw [one_div, inv_pow]]
        exact mul_le_mul_right (pow_le_pow_left' hinput _) _
  have hsplit :
      (fun i : A ⊕ B => wickJoinedNormAt ((O.term (Sum.inr i)).normalize ζ) κ b (s / 2)) =
        Sum.elim S T := by
    funext i
    cases i <;> rfl
  rw [hsplit, ENNReal.summable.tsum_sum ENNReal.summable,
    ENNReal.ofReal_add (mul_nonneg hL hx) (by positivity : 0 ≤ 2 * lam * x ^ 2)]
  exact add_le_add hs ht

/-- The higher-degree joined mass is a positive subseries of the full
joined mass, with exactly the same degree weights. -/
theorem wickJoinedHighMassAt_le_joinedNormAt {p} (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedHighMassAt K κ b s ≤ wickJoinedNormAt K κ b s := by
  unfold wickJoinedHighMassAt wickJoinedNormAt
  exact ENNReal.tsum_le_tsum (fun n => by split_ifs <;> simp)

end TiltedIsing.Impl.RG.Packet3
