-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingNorm
import Mathlib.Tactic

/-! # Contractive antisymmetrization of complete sourced charts -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The complete weighted sum contracts under the exterior projection
at each retained degree. -/
theorem sourcedJetRowNorm_alternating_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (F : SourcedJetRows Γ) :
    sourcedJetRowNorm Γ e (fun n => jetKernelOneStepAlternating (F n)) σ κ ρ s ≤
      sourcedJetRowNorm Γ e F σ κ ρ s := by
  unfold sourcedJetRowNorm
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro n
  simp only [tsum_fintype, Fintype.sum_prod_type]
  have h (R : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :
      (∑ a, ∑ x, ENNReal.ofReal (sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ *
        ‖R a x‖)) =
      ENNReal.ofReal (∑ a, ∑ x, sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ *
        ‖R a x‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs ⟨n, a, x⟩).le (norm_nonneg _))]
    exact Finset.sum_congr rfl fun a _ =>
      (ENNReal.ofReal_sum_of_nonneg (fun x _ =>
        mul_nonneg (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs ⟨n, a, x⟩).le (norm_nonneg _))).symm
  rw [h, h]
  exact ENNReal.ofReal_le_ofReal (sourcedJetChart_degree_alternating_mass_le Γ e σ κ ρ s hρ hs (F n))

/-- Encode the alternating projection in the same weighted absolute
sourced chart. -/
@[expose] noncomputable def sourcedJetChartAlternating
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : SourcedJetChart Γ) : SourcedJetChart Γ :=
  sourcedJetChartEncode Γ e σ κ ρ s hρ hs
    (fun n => jetKernelOneStepAlternating (sourcedJetChartDecode Γ e σ κ ρ s u n))
    ((sourcedJetRowNorm_alternating_le Γ e σ κ ρ s hρ hs _).trans_lt (by
      rw [sourcedJetChartDecode_norm Γ e σ κ ρ s hρ hs]
      exact ENNReal.ofReal_lt_top))

/-- Decoding applies the signed permutation average at the receiving word. -/
theorem sourcedJetChartAlternating_decode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : SourcedJetChart Γ) :
    sourcedJetChartDecode Γ e σ κ ρ s (sourcedJetChartAlternating Γ e σ κ ρ s hρ hs u) =
      fun n => jetKernelOneStepAlternating (sourcedJetChartDecode Γ e σ κ ρ s u n) :=
  sourcedJetChartDecode_encode Γ e σ κ ρ s hρ hs _ _

/-- Projecting a common-lift comparison to alternating rows costs no norm factor. -/
theorem sourcedJetChartAlternating_sub_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u v : SourcedJetChart Γ) :
    ‖sourcedJetChartAlternating Γ e σ κ ρ s hρ hs u -
      sourcedJetChartAlternating Γ e σ κ ρ s hρ hs v‖ ≤ ‖u - v‖ := by
  have hSub (U V : SourcedJetChart Γ) :
      sourcedJetChartDecode Γ e σ κ ρ s (U - V) =
        sourcedJetChartDecode Γ e σ κ ρ s U - sourcedJetChartDecode Γ e σ κ ρ s V := by
    funext n a x
    simp only [sourcedJetChartDecode, lp.coeFn_sub, Pi.sub_apply, sub_div]
  have hAlt (n) :
      jetKernelOneStepAlternating
        (sourcedJetChartDecode Γ e σ κ ρ s (u - v) n) =
      jetKernelOneStepAlternating (sourcedJetChartDecode Γ e σ κ ρ s u n) -
        jetKernelOneStepAlternating (sourcedJetChartDecode Γ e σ κ ρ s v n) := by
    funext a x
    simp only [hSub, jetKernelOneStepAlternating, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have h := sourcedJetRowNorm_alternating_le Γ e σ κ ρ s hρ hs
    (sourcedJetChartDecode Γ e σ κ ρ s (u - v))
  have heq :
      (fun n => jetKernelOneStepAlternating (sourcedJetChartDecode Γ e σ κ ρ s (u - v) n)) =
        sourcedJetChartDecode Γ e σ κ ρ s
          (sourcedJetChartAlternating Γ e σ κ ρ s hρ hs u -
           sourcedJetChartAlternating Γ e σ κ ρ s hρ hs v) := by
    calc
      _ = (fun n => jetKernelOneStepAlternating (sourcedJetChartDecode Γ e σ κ ρ s u n)) -
          (fun n => jetKernelOneStepAlternating (sourcedJetChartDecode Γ e σ κ ρ s v n)) :=
        funext hAlt
      _ = _ := by rw [hSub, sourcedJetChartAlternating_decode, sourcedJetChartAlternating_decode]
  rw [heq, sourcedJetChartDecode_norm Γ e σ κ ρ s hρ hs,
    sourcedJetChartDecode_norm Γ e σ κ ρ s hρ hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

end TiltedIsing.Impl.RG
