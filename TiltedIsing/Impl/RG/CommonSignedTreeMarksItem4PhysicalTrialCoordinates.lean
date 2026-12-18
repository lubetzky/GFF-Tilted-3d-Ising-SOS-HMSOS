-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTrialSampled
public import TiltedIsing.Impl.RG.CriticalFlowTailContraction
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-! # Weighted trial coordinates and the differentiated field units -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric ContinuousLinearMap

noncomputable section

/-- The coordinates of the trial multiply each quadratic and increment
by the shell weight (2^{k/8}). Their ordinary supremum ball is thus the
weighted trial ball. Only increments strictly before the terminal shell
enter its quartic history. -/
abbrev Item4Trial (J : ℕ) := Fin (J + 1) → Item4TrialQuadratic × ℂ

/-- Recover the normalized residual quadratic in the sampled units. -/
def item4TrialQuadratic {J : ℕ} (x : Item4Trial J) (k : ℕ) : Item4TrialQuadratic :=
  if hk : k < J + 1 then (criticalTailRatio : ℂ)^k • (x ⟨k, hk⟩).1 else 0

/-- Recover one physical quartic increment from the weighted variable. -/
def item4TrialIncrement {J : ℕ} (x : Item4Trial J) (k : ℕ) : ℂ :=
  if hk : k < J + 1 then (criticalTailRatio : ℂ)^k * (x ⟨k, hk⟩).2 else 0

/-- The finite product norm charges precisely the prescribed dyadic
weight at each trial shell. -/
theorem item4Trial_weighted_coordinate {J : ℕ} (x : Item4Trial J) (k : Fin (J + 1)) :
    criticalFlowHistoryWeight k.val *
        max ‖item4TrialQuadratic x k.val‖ ‖item4TrialIncrement x k.val‖ = ‖x k‖ := by
  have hCancel : criticalFlowHistoryWeight k.val * criticalTailRatio ^ k.val = 1 := by
    unfold criticalFlowHistoryWeight criticalTailRatio
    rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_pow]
  rw [item4TrialQuadratic, dite_eq_left k.isLt, item4TrialIncrement, dite_eq_left k.isLt,
    norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos criticalTailRatio_pos]
  rw [← mul_max_of_nonneg _ _ (pow_nonneg criticalTailRatio_pos.le _), ← mul_assoc, hCancel, one_mul]
  rfl

/-- Integrate the increments into quartics and keep the initial
quartic fixed. -/
def item4TrialQuartic {J : ℕ} (t : ℂ) (x : Item4Trial J) (k : Fin (J + 1)) : ℂ :=
  t + ∑ i ∈ Finset.range k.val, item4TrialIncrement x i

/-- The finite quartic integration is affine. Its linear part contains
only increments strictly before the receiving shell. -/
def item4TrialQuarticCLM (J : ℕ) : Item4Trial J →L[ℂ] (Fin (J + 1) → ℂ) :=
  pi fun k =>
    ∑ i : Fin k.val, (criticalTailRatio : ℂ)^i.val •
      ((snd ℂ Item4TrialQuadratic ℂ).comp (proj ⟨i.val, i.isLt.trans k.isLt⟩))

theorem item4TrialQuarticCLM_apply {J : ℕ} (x : Item4Trial J) (k : Fin (J + 1)) :
    item4TrialQuarticCLM J x k = item4TrialQuartic 0 x k := by
  simp only [item4TrialQuarticCLM, coe_pi', sum_apply,
    smul_apply, comp_apply, coe_snd', proj_apply, smul_eq_mul,
    item4TrialQuartic, zero_add, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by
    rw [item4TrialIncrement, dite_eq_left (i.isLt.trans k.isLt)]

theorem item4TrialQuartic_hasFDerivAt {J : ℕ} (t : ℂ) (x : Item4Trial J) :
    HasFDerivAt (item4TrialQuartic t) (item4TrialQuarticCLM J) x := by
  have h : item4TrialQuartic t = fun u => (fun _ => t) + item4TrialQuarticCLM J u := by
    funext u k
    rw [Pi.add_apply, item4TrialQuarticCLM_apply, item4TrialQuartic, item4TrialQuartic, zero_add]
  rw [h]
  exact (item4TrialQuarticCLM J).hasFDerivAt.const_add _

/-- The physical quartic radius is bounded uniformly in depth by the
geometric sum of the weighted increments. -/
theorem item4TrialQuartic_norm_le {J : ℕ} (t : ℂ) (x : Item4Trial J) :
    ‖item4TrialQuartic t x‖ ≤ ‖t‖ + ‖x‖ / (1 - criticalTailRatio) := by
  have hTail := sub_pos.mpr criticalTailRatio_lt_one
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  have hTerm (i : ℕ) (hi : i < k.val) :
      ‖item4TrialIncrement x i‖ ≤ criticalTailRatio ^ i * ‖x‖ := by
    rw [item4TrialIncrement, dite_eq_left (hi.trans k.isLt), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos criticalTailRatio_pos]
    exact mul_le_mul_of_nonneg_left
      ((_root_.norm_snd_le _).trans (norm_le_pi_norm x _)) (pow_nonneg criticalTailRatio_pos.le _)
  have hsum : ∑ i ∈ Finset.range k.val, criticalTailRatio ^ i ≤ (1 - criticalTailRatio)⁻¹ := by
    have h := summable_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one
    rw [← tsum_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one]
    exact h.sum_le_tsum _ (fun _ _ => pow_nonneg criticalTailRatio_pos.le _)
  calc
    ‖item4TrialQuartic t x k‖ ≤ ‖t‖ + ∑ i ∈ Finset.range k.val, ‖item4TrialIncrement x i‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ ‖t‖ + ∑ i ∈ Finset.range k.val, criticalTailRatio ^ i * ‖x‖ :=
      add_le_add_right (Finset.sum_le_sum fun i hi => hTerm i (Finset.mem_range.mp hi)) _
    _ ≤ ‖t‖ + ‖x‖ / (1 - criticalTailRatio) := by
      rw [← Finset.sum_mul, div_eq_mul_inv, mul_comm ‖x‖]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)) _

/-- Convert one normalized residual quadratic to its old-field slot.
The inhomogeneous term in its differential is the residual quadratic
times the derivative of the incoming ratio. -/
theorem item4Trial_oldQuadratic_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : E → Item4TrialQuadratic} {z : E → ℂ} {x : E}
    {dq : E →L[ℂ] Item4TrialQuadratic} {dz : E →L[ℂ] ℂ}
    (hQ : HasFDerivAt q dq x) (hZ : HasFDerivAt z dz x) :
    HasFDerivAt (fun y => (1 + z y) • q y)
      ((1 + z x) • dq + dz.smulRight (q x)) x := by
  change HasFDerivAt ((fun y => 1 + z y) • q) ((1 + z x) • dq + dz.smulRight (q x)) x
  exact (hZ.const_add 1).smul hQ

/-- Moving an earlier ratio at fixed residual quadratic changes the
stored old-field local by the quadratic times the ratio direction. -/
theorem item4Trial_earlierRatio_direction (q : Item4TrialQuadratic) (z dz : ℂ) :
    HasDerivAt (fun s : ℂ => (1 + (z + s * dz)) • q) (dz • q) 0 := by
  have h : HasDerivAt (fun s : ℂ => 1 + (z + s * dz)) dz 0 := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℂ)).mul_const dz).const_add z).const_add 1
  exact h.smul_const q

/-- The Taylor history encodes the trial quadratic in the old-field slot
at positive shells. Its separate endpoint retains the zero-shell local. -/
def item4TrialTaylorEncoder {J : ℕ} (t : ℂ) (x : Item4Trial J) (z : ℕ → ℂ) :
    Item4PhysicalHistory J :=
  item4PhysicalHistoryFromPrefix J
    (fun k => item4TrialTaylorHistory (item4TrialQuadratic x)
      (physicalT2ExtendPrefix (item4TrialQuartic t x)) z k.val)

private theorem item4TrialQuadratic_norm_le {J : ℕ} (x : Item4Trial J) (k : ℕ) :
    ‖item4TrialQuadratic x k‖ ≤ ‖x‖ := by
  by_cases hk : k < J + 1
  · rw [item4TrialQuadratic, dite_eq_left hk, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos criticalTailRatio_pos]
    exact (mul_le_mul_of_nonneg_left ((_root_.norm_fst_le _).trans (norm_le_pi_norm x _))
      (pow_nonneg criticalTailRatio_pos.le _)).trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ criticalTailRatio_pos.le criticalTailRatio_lt_one.le))
  · simp only [item4TrialQuadratic, dite_eq_right hk, norm_zero, norm_nonneg]

/-- One bound on the entire encoded prefix, with no dependence on its
length. The normalized quadratic is multiplied by its incoming ratio
once before the reserve is applied. -/
theorem item4TrialTaylorEncoder_norm_le {J : ℕ} (t : ℂ) (x : Item4Trial J) (z : ℕ → ℂ)
    {b a M : ℝ} (hb : ‖x‖ ≤ b) (ha : 0 ≤ a) (hz : ∀ k, ‖z k‖ ≤ a)
    (hM : ‖item4TrialQuartic t x‖ ≤ M) :
    ‖item4TrialTaylorEncoder t x z‖ ≤ max M (max ((1 + a) * b) a) := by
  let L := item4TrialQuartic t x
  let g := max M (max ((1 + a) * b) a)
  have hg : 0 ≤ g := ha.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL (k : Fin (J + 1)) : ‖physicalT2ExtendPrefix L k.val‖ ≤ M := by
    simpa only [physicalT2ExtendPrefix, dite_eq_left (Nat.le_of_lt_succ k.isLt), Fin.eta] using
      (norm_le_pi_norm L k).trans hM
  have hNorm (i : Fin J) :
      ‖(1 + z (i.val + 1)) • item4TrialQuadratic x (i.val + 1)‖ ≤ (1 + a) * b := by
    rw [norm_smul]
    exact mul_le_mul ((norm_add_le _ _).trans (by simpa using hz (i.val + 1)))
      ((item4TrialQuadratic_norm_le x _).trans hb) (norm_nonneg _) (by positivity)
  change max ‖physicalT2ExtendPrefix L 0‖
    ‖fun i : Fin J => item4TrialTaylorHistory (item4TrialQuadratic x)
      (physicalT2ExtendPrefix L) z (i.val + 1)‖ ≤ g
  refine max_le ((hL 0).trans (le_max_left _ _)) ((pi_norm_le_iff_of_nonneg hg).mpr fun i => ?_)
  have hq (i : Fin J) :
      ‖((1 + z (i.val + 1)) • item4TrialQuadratic x (i.val + 1)).1‖ ≤ g :=
    (_root_.norm_fst_le _).trans ((hNorm i).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hv (i : Fin J) :
      ‖((1 + z (i.val + 1)) • item4TrialQuadratic x (i.val + 1)).2‖ ≤ g :=
    (_root_.norm_snd_le _).trans ((hNorm i).trans ((le_max_left _ _).trans (le_max_right _ _)))
  refine max_le (max_le (hq i) (max_le (hv i) ((hL i.succ).trans (le_max_left _ _)))) ?_
  exact (hz _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The positive-shell history has the Fréchet derivative of its
quadratic, quartic and incoming scalar coordinates. -/
theorem item4TrialTaylorEncoder_differentiableAt {J : ℕ} (t : ℂ) (x : Item4Trial J)
    (z : Item4Trial J → ℕ → ℂ)
    (hz : ∀ k, DifferentiableAt ℂ (fun y => z y k) x) :
    DifferentiableAt ℂ (fun y => item4TrialTaylorEncoder t y (z y)) x := by
  have hQuartic (k : Fin (J + 1)) :
      DifferentiableAt ℂ (fun y => physicalT2ExtendPrefix (item4TrialQuartic t y) k.val) x := by
    have h := (proj (R := ℂ) (φ := fun _ : Fin (J + 1) => ℂ) k).differentiableAt.comp x
      (item4TrialQuartic_hasFDerivAt t x).differentiableAt
    simpa only [Function.comp_def, proj_apply, physicalT2ExtendPrefix,
      dite_eq_left (Nat.le_of_lt_succ k.isLt), Fin.eta] using h
  have hQuad (k : Fin (J + 1)) :
      DifferentiableAt ℂ (fun y => (1 + z y k.val) • item4TrialQuadratic y k.val) x := by
    let L : Item4Trial J →L[ℂ] Item4TrialQuadratic :=
      (criticalTailRatio : ℂ)^k.val • ((fst ℂ Item4TrialQuadratic ℂ).comp (proj k))
    have hL : DifferentiableAt ℂ (fun y => item4TrialQuadratic y k.val) x := by
      have hL : (fun y => item4TrialQuadratic y k.val) = ⇑L := by
        funext y
        simp only [L, smul_apply, comp_apply, coe_fst', proj_apply, item4TrialQuadratic,
          dite_eq_left k.isLt, Fin.eta]
      rw [hL]
      exact L.differentiableAt
    exact ((hz k.val).const_add 1).smul hL
  apply (hQuartic 0).prodMk
  refine differentiableAt_pi.mpr fun k => ?_
  exact (((hQuad k.succ).fst.prodMk ((hQuad k.succ).snd.prodMk (hQuartic k.succ))).prodMk
    (hz k.succ.val))

end
end TiltedIsing.Impl.RG.Packet3
