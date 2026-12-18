-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedStop
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSizeReserve
import all TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedStop
import Mathlib.Tactic

/-! # Incoming engineering mass at a support-independent stopping floor -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The measured grid-word mass at any guarded stop. The cutoff on
the outer size pays the support-dependent injection prefactors, while
the lower stop floor is the common geometric floor. The output is the full
incoming engineering mass for the terminal contraction, with the rate
at the next scale (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixedMass_atStop_of_outerSize_and_orderComparison
    (lo b c c' B₀ B₁ L η Pbound dmin : ℝ) (hlo : 0 < lo)
    (hc' : 0 < c') (hcc' : c' < c)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hL : 0 ≤ L) (hη : 0 < η)
    (hP : 0 ≤ Pbound) (hdmin : 0 < dmin) :
    ∃ outer Ubound : ℝ, 0 < outer ∧ 0 < Ubound ∧
    ∀ (D : InfraredShellData) (N : ℝ) (J : ℕ), 0 ≤ N →
    dmin ≤ D.dStar.val → outer ≤ N * D.dStar.val →
    lo ≤ N * infraredScale D (J + 1) →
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
  obtain ⟨outer, C, hOuter₀, hC, hreserve⟩ :=
    hmsosSampledShell_stoppedReserve_of_sizeAndVacuumAndMarkedStep lo b c c' B₀ B₁ L η
      hlo hc' hcc' hB₀ hB₁ hL hη 0
  refine ⟨outer, (Pbound + C) * Real.sqrt (2 / dmin), hOuter₀, by positivity, ?_⟩
  intro D N J hN hd hOuter hfloor Γ _ τ d n grid site G κ ρ sHistory U K₀ rows s K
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
      (hreserve D N hN J vacuum marked hOuter hfloor hn hvac hseed hstep J le_rfl).2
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
