-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumRootSeries
import Mathlib.Tactic

/-! # The root series of the datum bounds at two or more external legs

`uvPlaneDatum_rootSeries_le_two` is `uvPlaneDatum_rootSeries_le` without the existence of a child of
degree above two, which holds for `e ≥ 4` and fails for `e = 2`. All children may then have two legs,
and the constant `cap` of the large child is replaced by `cap + Q/2` for every child:
`uvPlaneDatum_childProduct_le` replaces `uvPlaneDatum_childProduct_le_of_large`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped ENNReal

private theorem uvPlaneDatum_addressChild_normalize_two {t : ℝ} (ht : 0 < t) (m : ℕ) (A Q : ℝ≥0∞) :
    (m.factorial : ℝ≥0∞)⁻¹ *
      (((m.factorial : ℝ≥0∞)*A + (if m = 2 then Q else 0)) / ENNReal.ofReal (t^m)) =
        (ENNReal.ofReal t)⁻¹ ^ m * (if m = 2 then A + Q/2 else A) := by
  have hf : (m.factorial : ℝ≥0∞) * (m.factorial : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_ne_zero m)) (ENNReal.natCast_ne_top _)
  rw [ENNReal.ofReal_pow ht.le, div_eq_mul_inv, ENNReal.inv_pow, ← mul_assoc,
    mul_comm _ ((ENNReal.ofReal t)⁻¹ ^ m), mul_add]
  rw [← mul_assoc, mul_comm _ (m.factorial : ℝ≥0∞), hf, one_mul]
  by_cases hm : m = 2
  · subst m
    norm_num [Nat.factorial, div_eq_mul_inv, mul_comm]
  · simp [hm]

/-- **Normalization of the layout term at a general external count, without a large child.** -/
theorem uvPlaneDatum_layoutNormalization_two {e r k : ℕ} (d : UVPlaneDatum e r k)
    {t : ℝ} (ht : 0 < t)
    (G C A Q : ℝ≥0∞) :
    let m (i : Fin (r+1)) := (d.val.family.words i).length
    let N i := (((m i).factorial : ℝ≥0∞) * A + (if m i = 2 then Q else 0)) /
      ENNReal.ofReal (t^(m i))
    ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))⁻¹) *
      (G^k * (C^r * ∏ i, N i)) ≤
      ((r+1).factorial : ℝ≥0∞)⁻¹ *
        (G^k * C^r * (ENNReal.ofReal t)⁻¹ ^ (2*(r+k)+e) * ((A + Q/2) * (A + Q/2)^r)) := by
  intro m N
  have hfac :
      ENNReal.ofReal ((((r+1).factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))⁻¹) =
        ((r+1).factorial : ℝ≥0∞)⁻¹ * ∏ i, ((m i).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    simp only [ENNReal.ofReal_natCast]
    have hEq (i : Fin (r+1)) :
        (((m i).factorial : ℝ≥0∞)⁻¹) = ENNReal.ofReal (((m i).factorial : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    have hP : (∏ i, ((m i).factorial : ℝ≥0∞))⁻¹ =
        ∏ i, ((m i).factorial : ℝ≥0∞)⁻¹ := by
      calc
        _ = ENNReal.ofReal ((∏ i, ((m i).factorial : ℝ))⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
          simp only [ENNReal.ofReal_natCast]
        _ = _ := by
          rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
          simp only [hEq]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top (fun _ _ => ENNReal.natCast_ne_top _)))
      (Or.inl (ENNReal.natCast_ne_top _)), hP]
  rw [hfac]
  calc
    _ = ((r+1).factorial : ℝ≥0∞)⁻¹ *
        (G^k * C^r * ∏ i, (((m i).factorial : ℝ≥0∞)⁻¹ * N i)) := by
      rw [Finset.prod_mul_distrib]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      rw [mul_assoc (G^k * C^r)]
      apply mul_le_mul' le_rfl
      exact uvPlaneDatum_childProduct_le d le_self_add
        (fun i => ((m i).factorial : ℝ≥0∞)⁻¹ * N i)
        (fun i => (uvPlaneDatum_addressChild_normalize_two ht (m i) A Q).le)

/-- **The root series of the datum bounds at a general external count `e ≥ 2`**, without a large
child: the constant `cap` of the large child is replaced by `cap + Q/2`. -/
theorem uvPlaneDatum_rootSeries_le_two (e : ℕ) (he : 2 ≤ e) {t : ℝ} (ht : 0 < t)
    (E cap Q G C : ℝ≥0∞)
    (Dm : (r k : ℕ) → UVPlaneDatum e r k → ℝ≥0∞)
    (hDm : ∀ r k (d : UVPlaneDatum e r k), Dm r k d ≤ E * (((r+1).factorial : ℝ≥0∞) *
      ∑ _σ : Equiv.Perm (Fin d.val.external),
        ∑ h : JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex,
          ∑ _l : Fin (r+1), uvPlaneDatumTerm t cap Q G C d h)) :
    (∑' r, ∑' k, ∑ d : UVPlaneDatum e r k, ((r+1).factorial : ℝ≥0∞)⁻¹ * Dm r k d) ≤
      (2^(3*e-2) * (e.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹^e * (E * (cap + Q/2))) /
        ((1-512*(ENNReal.ofReal t)⁻¹^2*(2*C)*(cap + Q/2)) *
          (1-1024*(ENNReal.ofReal t)⁻¹^2*G)) := by
  classical
  have hq (r k : ℕ) (d : UVPlaneDatum e r k) (h : JetKernelOneStepWickHistories
      d.val.family.blackVertex d.val.family.whiteVertex) :
      E * ((r+1 : ℕ) : ℝ≥0∞) * uvPlaneDatumTerm t cap Q G C d h ≤
        ((r+1).factorial : ℝ≥0∞)⁻¹ * (G^k * (2*C)^r * (ENNReal.ofReal t)⁻¹ ^ (2*(r+k)+e) *
          ((E * (cap + Q/2)) * (cap + Q/2)^r)) := by
    have hk : d.val.pairs - h.1.val.toList.length = k := by
      rw [uvPlaneCorrectionHistory_treeLength d.val h, d.property.2]
      omega
    have hr : ((r+1 : ℕ) : ℝ≥0∞) ≤ 2^r := by
      have h1 : r + 1 ≤ 2^r := Nat.succ_le_of_lt Nat.lt_two_pow_self
      exact_mod_cast h1
    have hn := uvPlaneDatum_layoutNormalization_two d ht G C cap Q
    dsimp only at hn
    unfold uvPlaneDatumTerm
    rw [hk]
    generalize ENNReal.ofReal ((((r+1).factorial : ℝ) *
      ∏ i, ((d.val.family.words i).length.factorial : ℝ))⁻¹) = ρ at hn ⊢
    generalize (∏ i, ((((d.val.family.words i).length.factorial : ℝ≥0∞) * cap +
        (if (d.val.family.words i).length = 2 then Q else 0)) /
        ENNReal.ofReal (t^((d.val.family.words i).length)))) = P at hn ⊢
    calc
      E * ((r+1 : ℕ) : ℝ≥0∞) * (ρ * (G^k * C^r * P)) ≤ E * 2^r * (ρ * (G^k * (C^r * P))) := by
        calc _ = E * ((r+1 : ℕ) : ℝ≥0∞) * (ρ * (G^k * (C^r * P))) := by ring
          _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hr) le_rfl
      _ ≤ E * 2^r * (((r+1).factorial : ℝ≥0∞)⁻¹ *
        (G^k * C^r * (ENNReal.ofReal t)⁻¹ ^ (2*(r+k)+e) * ((cap + Q/2) * (cap + Q/2)^r))) :=
        mul_le_mul' le_rfl hn
      _ = _ := by
        rw [mul_pow]
        ring
  refine le_trans ?_ (uvPlaneDatum_totalMass_le_of_layoutCap e he
    (fun r k d π h => E * ((r+1 : ℕ) : ℝ≥0∞) * uvPlaneDatumTerm t cap Q G C d h)
    (ENNReal.ofReal t)⁻¹ G (2*C) (E * (cap + Q/2)) (cap + Q/2) (fun r k d π h => hq r k d h))
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun k => Finset.sum_le_sum fun d _ => ?_
  have hfac : ((r+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_ne_zero _)) (ENNReal.natCast_ne_top _)
  calc
    _ ≤ ((r+1).factorial : ℝ≥0∞)⁻¹ * (E * (((r+1).factorial : ℝ≥0∞) *
        ∑ _σ : Equiv.Perm (Fin d.val.external),
          ∑ h : JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex,
            ∑ _l : Fin (r+1), uvPlaneDatumTerm t cap Q G C d h)) :=
      mul_le_mul' le_rfl (hDm r k d)
    _ = ∑ _σ : Equiv.Perm (Fin d.val.external),
          ∑ h : JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex,
            E * ((r+1 : ℕ) : ℝ≥0∞) * uvPlaneDatumTerm t cap Q G C d h := by
      have hl : ∀ x : ℝ≥0∞, ∑ _l : Fin (r+1), x = ((r+1 : ℕ) : ℝ≥0∞) * x := fun x => by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [hl]
      generalize hSdef : (∑ _σ : Equiv.Perm (Fin d.val.external),
          ∑ h : JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex,
            (((r+1 : ℕ) : ℝ≥0∞) * uvPlaneDatumTerm t cap Q G C d h)) = S
      have hS : (∑ _σ : Equiv.Perm (Fin d.val.external),
          ∑ h : JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex,
            E * ((r+1 : ℕ) : ℝ≥0∞) * uvPlaneDatumTerm t cap Q G C d h) = E * S := by
        rw [← hSdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring
      rw [hS]
      calc
        _ = (((r+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞)) * (E * S) := by ring
        _ = _ := by rw [hfac, one_mul]

end TiltedIsing.Impl.RG.Packet3
