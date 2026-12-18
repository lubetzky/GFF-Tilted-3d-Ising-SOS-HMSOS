-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Centre

import TiltedIsing.Impl.RG.CommonSignedTreeMarksAffineEndpoint
import Mathlib.Tactic

/-! # Activity-scaled neighbourhood for the canonical item 4 addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4_history_norm_le {J : ℕ} {D : KernelChart} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (x : Item4EndpointCoordinates D.p Q J) (hε : 0 ≤ P.activity)
    (k : ℕ) :
    ‖(x.pencil P.activity P.relativeActivity P.ratio).history k‖ ≤ P.activity * ‖x‖ := by
  cases k with
  | zero =>
    change ‖(((0 : Fin 2 → ℂ), 0, (P.activity : ℂ) • x.2.2.1.1), (0 : ℂ))‖ ≤ _
    have hx : ‖x.2.2.1.1‖ ≤ ‖x‖ :=
      (norm_fst_le x.2.2.1).trans
        ((norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x)))
    simp only [Prod.norm_def, norm_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hε, max_eq_right (mul_nonneg hε (norm_nonneg _)),
      max_eq_left (mul_nonneg hε (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left hx hε
  | succ k =>
    rw [Item4Coordinates.history]
    split_ifs with hk
    · change ‖(P.activity : ℂ) • x.2.2.1.2 ⟨k, hk⟩‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      apply mul_le_mul_of_nonneg_left _ hε
      exact (norm_le_pi_norm x.2.2.1.2 ⟨k, hk⟩).trans
        ((norm_snd_le x.2.2.1).trans
          ((norm_fst_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))))
    · simpa only [norm_zero] using mul_nonneg hε (norm_nonneg x)

private theorem item4_covariance_norm_mul_le {J : ℕ} {D : KernelChart}
    {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (x : Item4EndpointCoordinates D.p Q J)
    (k : ℕ) (hk : k ≤ J) (hη : 0 < P.relativeActivity k) :
    ‖(x.pencil P.activity P.relativeActivity P.ratio).1.covariance k‖ *
      P.relativeActivity k ≤ ‖x‖ := by
  rw [PrimitivePencilCoordinates.covariance, dite_eq_left (Nat.lt_succ_of_le hk)]
  change ‖x.2.1 ⟨k, Nat.lt_succ_of_le hk⟩ / (P.relativeActivity k : ℂ)‖ *
    P.relativeActivity k ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, div_mul_cancel₀ _ hη.ne']
  exact (norm_le_pi_norm x.2.1 ⟨k, Nat.lt_succ_of_le hk⟩).trans
    ((norm_fst_le x.2).trans (norm_snd_le x))

/-- A radius below one works in the same scaled coordinates at every depth.
On that ball the primitive covariance stays within the relative unit disc,
the history stays within the enlarged ordinary activity, and the supplied
outgoing divisor has its own relative disc. -/
theorem Item4Pencil.scaledBall_of_admissible {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (r : ℝ) (hr : r ≤ 1) (hε : 0 ≤ P.activity)
    (hcap : (1 + r) * P.activity ≤ 1 / 96)
    (hη : ∀ k ≤ J, 0 < P.relativeActivity k)
    (h₀ : (P.history 0).2 = 0) (hRef : 1 + P.ratio ≠ 0)
    (hh : ∀ k < J, ‖(P.history (k + 1)).1‖ ≤ P.activity ∧
      ‖(P.history (k + 1)).2‖ ≤ P.activity)
    (x : Item4EndpointCoordinates D.p Q J) (hx : x ∈ ball 0 r) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    (u 0).2 = 0 ∧ 1 + P.zRef x ≠ 0 ∧
      (∀ k ≤ J, ‖a.1.covariance k‖ ≤ (P.relativeActivity k)⁻¹ ∧
        ‖(u k).2‖ ≤ 1 / 96 ∧ 1 + (u k).2 ≠ 0) ∧
      ∀ k < J, ‖(u (k + 1)).1‖ ≤ (1 + r) * P.activity ∧
        ‖(u (k + 1)).2‖ ≤ (1 + r) * P.activity := by
  intro a u
  have hx' : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
  have hzero : (u 0).2 = 0 := by
    change (P.history 0).2 + (a.history 0).2 = 0
    rw [h₀, Item4Coordinates.history]
    exact zero_add _
  have hlocal (k : ℕ) (hk : k < J) :
      ‖(u (k + 1)).1‖ ≤ (1 + r) * P.activity ∧ ‖(u (k + 1)).2‖ ≤ (1 + r) * P.activity := by
    have hd := (item4_history_norm_le P x hε (k + 1)).trans
      (mul_le_mul_of_nonneg_left hx'.le hε)
    have hcost : P.activity + P.activity * r = (1 + r) * P.activity := by ring
    have h₁ := (norm_add_le (P.history (k + 1)).1 (a.history (k + 1)).1).trans
      (add_le_add (hh k hk).1 ((norm_fst_le _).trans hd))
    have h₂ := (norm_add_le (P.history (k + 1)).2 (a.history (k + 1)).2).trans
      (add_le_add (hh k hk).2 ((norm_snd_le _).trans hd))
    exact ⟨h₁.trans_eq hcost, h₂.trans_eq hcost⟩
  have hsmall {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
    intro h
    have he : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [he, norm_neg, norm_one] at hz
    exact (lt_irrefl _ hz)
  have hRef' : 1 + P.zRef x ≠ 0 := by
    have hz : ‖x.2.2.2‖ < 1 :=
      ((norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans (norm_snd_le x))).trans_lt
        (hx'.trans_le hr)
    have he : 1 + P.zRef x = (1 + P.ratio) * (1 + x.2.2.2) := by
      unfold Item4Pencil.zRef
      ring
    rw [he]
    exact mul_ne_zero hRef (hsmall hz)
  refine ⟨hzero, hRef', ?_, hlocal⟩
  intro k hk
  have hz : ‖(u k).2‖ ≤ 1 / 96 := by
    cases k with
    | zero => rw [hzero, norm_zero]; norm_num
    | succ k => exact (hlocal k (Nat.lt_of_succ_le hk)).2.trans hcap
  refine ⟨?_, hz, hsmall (hz.trans_lt (by norm_num))⟩
  rw [← one_div, le_div_iff₀ (hη k hk)]
  exact (item4_covariance_norm_mul_le P x k hk (hη k hk)).trans (hx'.le.trans hr)

/-- Restrict the joined spatial norm to smaller spatial and degree weights. -/
theorem item4_joined_mono_reserve {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {κ κ' b b' s : ℝ} (hκ : κ ≤ κ') (hb : 0 ≤ b) (hbb : b ≤ b')
    (hs : 0 ≤ s) : wickJoinedNormAt K κ b s ≤ wickJoinedNormAt K κ' b' s := by
  unfold wickJoinedNormAt
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul'
  · apply mul_le_mul_left
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hb hbb _) (Real.rpow_nonneg hs _))
  · apply ENNReal.tsum_le_tsum
    intro a
    apply ENNReal.tsum_le_tsum
    intro z
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hL := (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength (wickSpatialSites s z.val))
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hL)) (pow_nonneg hs _)

/-- The exact first incoming family on the scaled ball is bounded by the
centre activity plus the norm of the full endpoint displacement.
This supplies the shell-zero input to the ordinary normal-reserve induction. -/
theorem Item4Pencil.firstInputMass_of_endpointBudget {D : KernelChart}
    (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
      (δ : ℝ), 0 ≤ δ → 0 ≤ P.activity →
      κ.val ≤ Q.κ → b ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      ∀ x : Item4EndpointCoordinates D.p Q J,
        let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
        let U := D.rootInput (j := 0) (fun i => u i.val)
          (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
        (∑' i, wickJoinedNormAt (U.term i) κ.val b (infraredScale D.shell 0)) ≤
          ENNReal.ofReal (C * (δ + P.activity * x.endpointNorm)) := by
  obtain ⟨C, hC, hInput⟩ := D.firstPencilInput_joinedMass_of_joined κ b hb
  refine ⟨C, hC, ?_⟩
  intro J Q P δ hδ hε hκ hbQ hs hV h₀ x u U
  let s := infraredScale D.shell 0
  let dV := x.endpoint.smul (P.activity : ℂ)
  let H : Hist 0 := fun i => u i.val
  have hz : KernelChart.z H = 0 := by
    change (P.history 0).2 + ((x.pencil P.activity P.relativeActivity P.ratio).history 0).2 = 0
    rw [h₀, Item4Coordinates.history]
    exact zero_add _
  have hD : wickJoinedNormAt x.endpoint κ.val b s ≤ ENNReal.ofReal x.endpointNorm := by
    change wickJoinedNormAt x.endpoint κ.val b (infraredScale D.shell 0) ≤ _
    rw [← hs]
    exact (item4_joined_mono_reserve _ hκ (zero_le_one.trans hb) hbQ Q.scale_pos.le).trans_eq
      x.endpoint_joinedNorm
  have hX : wickJoinedNormAt (P.V.add dV) κ.val b s ≤ ENNReal.ofReal (δ + P.activity * x.endpointNorm) := by
    refine (wickJoinedNormAt_add_le _ _ κ.val b s).trans ?_
    have hm : 0 ≤ P.activity * x.endpointNorm := mul_nonneg hε (norm_nonneg _)
    dsimp only [dV]
    rw [ENNReal.ofReal_add hδ hm, ENNReal.ofReal_mul hε, wickJoinedNormAt_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    exact add_le_add hV (mul_le_mul_right hD _)
  exact hInput (P.V.add dV) _ (add_nonneg hδ (mul_nonneg hε (norm_nonneg _))) hX H hz

end TiltedIsing.Impl.RG.Packet3
