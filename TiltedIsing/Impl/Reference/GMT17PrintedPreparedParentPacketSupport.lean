-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import Mathlib.Tactic

/-! # Checkerboard character on the outgoing packet support -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped BigOperators

private theorem active_packet_norm {j : ℕ} (hj : 1 ≤ j) {p : Momentum}
    (hp : p ∈ allowedModes j) : momentumNorm p < (2 * Real.pi / 3) / (2 : ℝ) ^ j := by
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  by_contra! h
  apply hp
  cases j with
  | zero => omega
  | succ j =>
    apply theta_zero width_pos width_le_half_pi
    unfold width
    linarith

private theorem oddReciprocal_norm (m : Position) :
    Real.sqrt (Real.pi ^ 2 + Real.pi ^ 2) ≤
      momentumNorm ((Real.pi, Real.pi) - momentumShift m) := by
  have h (v : ℤ) : Real.pi ≤ |Real.pi - 2 * Real.pi * v| := by
    rcases le_or_gt v 0 with hv | hv
    · have hv' : (v : ℝ) ≤ 0 := by exact_mod_cast hv
      have hh := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.pi) hv'
      linarith [le_abs_self (Real.pi - 2 * Real.pi * v)]
    · have hv' : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v by omega)
      have hh := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 2 * Real.pi)
      linarith [neg_le_abs (Real.pi - 2 * Real.pi * v)]
  unfold momentumNorm momentumShift
  apply Real.sqrt_le_sqrt
  change _ ≤ (Real.pi - 2 * Real.pi * m.1)^2 + (Real.pi - 2 * Real.pi * m.2)^2
  have h₁ := (sq_le_sq₀ Real.pi_pos.le (abs_nonneg _)).mpr (h m.1)
  have h₂ := (sq_le_sq₀ Real.pi_pos.le (abs_nonneg _)).mpr (h m.2)
  simp only [sq_abs] at h₁ h₂
  linarith

private theorem momentumNorm_sum_le {n : ℕ} (p : Fin n → Momentum) :
    momentumNorm (∑ i, p i) ≤ ∑ i, momentumNorm (p i) := by
  let f (a : Momentum) : ℂ := ⟨a.1, a.2⟩
  have hnorm (a : Momentum) : ‖f a‖ = momentumNorm a := by
    rw [Complex.norm_def, Complex.normSq_apply, momentumNorm]
    simp [f, pow_two]
  have hsum : f (∑ i, p i) = ∑ i, f (p i) := by
    apply Complex.ext <;> simp [f, Prod.fst_sum, Prod.snd_sum]
  simp_rw [← hnorm]
  rw [hsum]
  exact norm_sum_le _ _

private theorem checkerboard_odd_pairing_zero {j n : ℕ} (hj : 1 ≤ j)
    (hn : (n + 1 : ℝ) * ((2 * Real.pi / 3) / (2 : ℝ) ^ j) ≤
      Real.sqrt (Real.pi ^ 2 + Real.pi ^ 2))
    (q : Probe j (n + 1)) (x : Fin (n + 1) → Position) :
    let Q : Probe j (n + 1) := ⟨Fin.cons (2 : Fin 4) (fun _ => 0), q.packet⟩
    torusPairing Q (fun k => ∏ i, positionCharacter (-k i) (x i)) = 0 := by
  intro Q
  have hF : ∑ i, fermiPoint (Q.color i) = (Real.pi, Real.pi) := by
    simp [Q, Fin.sum_univ_succ, fermiPoint]
  have hd (p : FreeMomenta n) :
      ∏ i, (Q.packet i).density (torusConservingMomenta Q.color p i) = 0 := by
    by_contra hnz
    let k := torusConservingMomenta Q.color p
    have hk (i : Fin (n + 1)) : momentumNorm (k i) < (2 * Real.pi / 3) / (2 : ℝ) ^ j :=
      active_packet_norm hj ((Q.packet i).supported (fun hi =>
        hnz (Finset.prod_eq_zero (Finset.mem_univ i) hi)))
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hk i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ] at hlt
    have hsum := (momentumNorm_sum_le k).trans_lt (hlt.trans_le hn)
    obtain ⟨m, hm⟩ := preparedParent_wrapMomentum_shift
      ((Real.pi, Real.pi) - ∑ i, p i)
    have he : (∑ i, k i) = (Real.pi, Real.pi) - momentumShift m := by
      rw [Fin.sum_univ_succ]
      change wrapMomentum ((∑ i, fermiPoint (Q.color i)) - ∑ i, p i) + ∑ i, p i = _
      rw [hF]
      let S : Momentum := ∑ i, p i
      let W := wrapMomentum ((Real.pi, Real.pi) - S)
      change W + S = (Real.pi, Real.pi) - momentumShift m
      calc
        W + S = (W + momentumShift m) + S - momentumShift m := by abel
        _ = _ := by rw [← hm]; abel
    exact (not_lt_of_ge (oddReciprocal_norm m)) (he ▸ hsum)
  simp [torusPairing, hd]

/-- On these outgoing supports the odd checkerboard character pairs to
zero. The bound compares the sum of the leg radii to the shortest odd
checkerboard reciprocal vector. The two-start formula still applies
when the support bound is unavailable. -/
theorem printedPrepared_packet_anchors_eq_two_even {j n : ℕ} (hj : 1 ≤ j)
    (hn : (n + 1 : ℝ) * ((2 * Real.pi / 3) / (2 : ℝ) ^ j) ≤
      Real.sqrt (Real.pi ^ 2 + Real.pi ^ 2))
    (q : Probe j (n + 1)) (x : Fin (n + 1) → Position) :
    let F (t : Position) := ∏ i, packetAt (q.packet i) (x i + t)
    (∑' t : Position, F t) = 2 * ∑' t : Position, F (chartCellDisplacement t) := by
  intro F
  let Q₀ : Probe j (n + 1) := ⟨fun _ => 0, q.packet⟩
  let Q₁ : Probe j (n + 1) := ⟨Fin.cons (2 : Fin 4) (fun _ => 0), q.packet⟩
  have h₀ : Summable F := by
    simpa [Q₀, F, fermiPoint, positionCharacter] using
      (preparedParent_torusPairing_hasSum_anchors Q₀ x).summable
  have h₁ := preparedParent_torusPairing_hasSum_anchors Q₁ x
  have hz := checkerboard_odd_pairing_zero hj hn q x
  change torusPairing Q₁ _ = 0 at hz
  rw [hz] at h₁
  apply printedPrepared_anchor_tsum_eq_two_even h₀
  simpa [Q₁, F, Fin.sum_univ_succ, fermiPoint] using h₁.tsum_eq

/-- Two and four outgoing legs satisfy the checkerboard support bound
from the first positive shell onward. -/
theorem printedPrepared_packet_anchors_eq_two_even_of_le_four
    {j n : ℕ} (hj : 1 ≤ j) (hn : n + 1 ≤ 4)
    (q : Probe j (n + 1)) (x : Fin (n + 1) → Position) :
    let F (t : Position) := ∏ i, packetAt (q.packet i) (x i + t)
    (∑' t : Position, F t) = 2 * ∑' t : Position, F (chartCellDisplacement t) := by
  apply printedPrepared_packet_anchors_eq_two_even hj _ q x
  have hp : (2 : ℝ) ≤ 2 ^ j := by
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  have hn' : (n + 1 : ℝ) ≤ 4 := by exact_mod_cast hn
  have h₁ : (2 * Real.pi / 3) / (2 : ℝ) ^ j ≤ Real.pi / 3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) Real.pi_pos.le]
  have h₂ : 4 * Real.pi / 3 ≤ Real.sqrt (Real.pi ^ 2 + Real.pi ^ 2) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg Real.pi]
  exact ((mul_le_mul hn' h₁ (by positivity) (by norm_num)).trans
    (by linarith : 4 * (Real.pi / 3) ≤ 4 * Real.pi / 3)).trans h₂

end TiltedIsing.Impl.Reference.GMT17Printed
