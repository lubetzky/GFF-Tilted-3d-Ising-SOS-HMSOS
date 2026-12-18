-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrderSum
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellStopRecurrence
import Mathlib.Tactic

/-! # Full signed mixed mass at the sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Quantitative comparison on one actual sampled word history. The
reference `P` is to be supplied by the signed quotient projection of
the planar child. `order` is its signed outgoing expansion before
alternation, in the same engineering units as the finite row.
The order-defect mass includes every planar input degree before
contraction, including degrees beyond the finite input range. -/
structure HmsosSampledFiniteMixedRowsAt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (κ ρ : ℝ)
    (sHistory : ℕ → ℝ) (U : ℕ → FiniteVolumeJetChart Γ)
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (D : InfraredShellData) (N : ℝ) (J : ℕ)
    (b c B₀ B₁ L η Pbound : ℝ) : Prop where
  witness : ∃ (P : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
      (order : ℕ → ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
      (W : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℝ) (vacuum : ℕ → ℝ),
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ sHistory U K₀
    let row j := hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ (sHistory j) (U j)
    let finite j r (q : HmsosSampledShellAbsoluteWord Γ d) :=
      (G.fieldScale j) ^ (2 * (q.1.val + 1)) * (row j (K j) r q - row j 0 r q)
    let marked j := ∑ q, W j q * ‖K j q - P j q‖
    let R := N * D.dStar.val
    (∀ j ≤ J, ∀ q, 0 < W j q) ∧
    (∀ (j : ℕ), j ≤ J → ∀ (k : Fin d) (q : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ])
      (σ : Equiv.Perm (Fin (2 * (k.val + 1)))), W j ⟨k, q ∘ σ⟩ = W j ⟨k, q⟩) ∧
    (∀ q, hmsosSampledFiniteMixedWeight Γ (infraredScale D (J + 1)) ρ q ≤ W J q) ∧
    (∑ q, W J q * ‖P J q‖) ≤ Pbound * dyadicWeight (3 / 4) J ∧
    (∀ j < J, vacuum j ≤ B₀ * Real.exp (-c * Real.sqrt (dyadicScale j * R))) ∧
    marked 0 ≤ B₁ * dyadicSourceTerm (3 / 4) c R 0 ∧
    (∀ j < J, marked j ≤ η →
      (∀ q, Summable (fun r => ‖order j r q‖)) ∧
      Summable (fun r => ∑ q, W (j + 1) q * ‖finite j r q - order j r q‖) ∧
      P (j + 1) = hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' r, order j r q) ∧
      (∑' r, ∑ q, W (j + 1) q * ‖finite j r q - order j r q‖) ≤
        Real.exp (b * Real.log 2) * marked j + L * dyadicWeight (3 / 4) (j + 1) * vacuum j +
          B₁ * dyadicSourceTerm (3 / 4) c R (j + 1))

private theorem sampledFiniteMixed_halfWeight_le
    (D : InfraredShellData) (J : ℕ) {dmin : ℝ} (hdmin : 0 < dmin) (hd : dmin ≤ D.dStar.val) :
    dyadicWeight (1 / 2) J ≤ Real.sqrt (2 / dmin) * Real.sqrt (infraredScale D (J + 1)) := by
  have hdy : dyadicWeight (1 / 2) J = Real.sqrt (((2 : ℝ) ^ J)⁻¹) := by
    rw [dyadicWeight_eq_rpow, Real.sqrt_eq_rpow, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  rw [hdy, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / dmin)]
  apply Real.sqrt_le_sqrt
  rw [infraredScale, pow_succ]
  calc
    _ = (2 / dmin) * (dmin / ((2 : ℝ) ^ J * 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd (by positivity)) (by positivity)

set_option backward.isDefEq.respectTransparency false in
/-- The measured connected-order defect and the planar three-quarter
mass give the full signed mixed word bound at the sampled stop.
The floor and the terminal bound are chosen before the member,
size, twist and source amplitude (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixedMass_atStop_of_orderComparison
    (b c c' B₀ B₁ L η Pbound dmin : ℝ)
    (hc' : 0 < c') (hcc' : c' < c)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hL : 0 ≤ L) (hη : 0 < η)
    (hP : 0 ≤ Pbound) (hdmin : 0 < dmin) :
    ∃ lo Ubound : ℝ, 0 < lo ∧ 0 < Ubound ∧
    ∀ (D : InfraredShellData) (N : ℝ) (J : ℕ), 0 ≤ N →
    dmin ≤ D.dStar.val → lo ≤ N * infraredScale D (J + 1) →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ}
      (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
      (G : HmsosCanonicalSampledShells d) (κ ρ : ℝ)
      (sHistory : ℕ → ℝ) (U : ℕ → FiniteVolumeJetChart Γ)
      (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ),
    HmsosSampledFiniteMixedRowsAt Γ τ grid site G κ ρ sHistory U K₀ D N J
      b c B₀ B₁ L η Pbound →
    let s := infraredScale D (J + 1)
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ sHistory U K₀
    (∑ q, hmsosSampledFiniteMixedWeight Γ s ρ q * ‖K J q‖) ≤ Ubound * Real.sqrt s := by
  obtain ⟨lo, C, hlo, hC, hreserve⟩ :=
    hmsosSampledShell_stoppedReserve_of_vacuumAndMarkedStep b c c' B₀ B₁ L η
      hc' hcc' hB₀ hB₁ hL hη 0
  refine ⟨lo, (Pbound + C) * Real.sqrt (2 / dmin), hlo, by positivity, ?_⟩
  intro D N J hN hd hfloor Γ _ τ d n grid site G κ ρ sHistory U K₀ rows s K
  obtain ⟨P, order, W, vacuum, hW, hperm, hterminal, hPmass, hvac, hseed, hrows⟩ := rows.witness
  let marked j := ∑ q, W j q * ‖K j q - P j q‖
  let R := N * D.dStar.val
  have hn (j : ℕ) (hj : j ≤ J) : 0 ≤ marked j :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (hW j hj q).le (norm_nonneg _))
  have hstep (j : ℕ) (hj : j < J) (hsmall : marked j ≤ η) :
      marked (j + 1) ≤ Real.exp (b * Real.log 2) * marked j +
        L * dyadicWeight (3 / 4) (j + 1) * vacuum j +
          B₁ * dyadicSourceTerm (3 / 4) c R (j + 1) := by
    obtain ⟨hplanar, hsum, heq, hbound⟩ := hrows j hj hsmall
    have hT := hmsosSampledShell_orderSummable_of_weightedDefect _ _ (W (j + 1))
      (hW (j + 1) hj) hplanar hsum
    unfold marked
    rw [heq]
    apply (hmsosSampledShell_gridWordHistory_succ_defect_le Γ τ grid site G κ ρ sHistory U K₀
      j (order j) (W (j + 1)) (fun q => (hW (j + 1) hj q).le) (hperm (j + 1) hj)
      hT hplanar).trans hbound
  have hdefect : marked J ≤ C * dyadicSourceTerm (1 / 2) c' R J := by
    simpa only [pow_zero, one_mul] using
      (hreserve D N hN J vacuum marked hfloor hn hvac hseed hstep J le_rfl).2
  have hthree : dyadicWeight (3 / 4) J ≤ dyadicWeight (1 / 2) J := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold dyadicWeight
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg J)) hlog))
  have hwinding : dyadicSourceTerm (1 / 2) c' R J ≤ dyadicWeight (1 / 2) J := by
    unfold dyadicSourceTerm
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Real.sqrt_nonneg _)))
  calc
    _ ≤ ∑ q, W J q * ‖K J q‖ :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (hterminal q) (norm_nonneg _))
    _ ≤ (∑ q, W J q * ‖P J q‖) + marked J := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' _ _) (hW J le_rfl q).le
    _ ≤ Pbound * dyadicWeight (3 / 4) J + C * dyadicSourceTerm (1 / 2) c' R J :=
      add_le_add hPmass hdefect
    _ ≤ (Pbound + C) * dyadicWeight (1 / 2) J := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hthree hP) (mul_le_mul_of_nonneg_left hwinding hC.le)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sampledFiniteMixed_halfWeight_le D J hdmin hd) (by positivity)

end TiltedIsing.Impl.Transfer

end
