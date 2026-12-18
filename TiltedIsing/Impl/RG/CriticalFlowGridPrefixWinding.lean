-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPrefixChartWinding
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeTail
import Mathlib.Tactic

/-! # Winding propagation in the assembled shifted-grid recursion -/

public section
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The discarded degrees fit a stretched-exponential winding bound
on meshes with at least one grid generator per linear size. -/
theorem finiteVolumeBBFGrid_degreeReserve_le_winding
    (d : ℕ) (N s : ℝ) (hN : 1 ≤ N) (hd : N ≤ d)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    (4 / 5 : ℝ) ^ (2 * d + 2) ≤
      Real.exp (-(Real.log (5 / 4 : ℝ)) * Real.sqrt (N * s)) := by
  have hNs : 0 ≤ N * s := mul_nonneg (by linarith) hs
  have hroot : Real.sqrt (N * s) ≤ N := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, (mul_le_mul_of_nonneg_left hs₁ (by linarith)).trans
      (by nlinarith [mul_nonneg (show 0 ≤ N by linarith) (sub_nonneg.mpr hN)])⟩
  have hlog : 0 ≤ Real.log (5 / 4 : ℝ) := Real.log_nonneg (by norm_num)
  calc
    _ = Real.exp (-(Real.log (5 / 4 : ℝ)) * (2 * d + 2 : ℕ)) := by
      rw [mul_comm (-(Real.log (5 / 4 : ℝ))), Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by push_cast; linarith) (neg_nonpos.mpr hlog))

/-- The actual grid chart recursion inherits the prefix winding bound
from the complete degree comparison, once the omitted degrees and the
bulk chart's ball margin are controlled. The incoming local correction
is the same in the response estimate and in the winding comparison. -/
theorem criticalPrefixGridChartWinding_le_of_fullDegreeShells
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (a c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c)
    (hdegreeRate : c ≤ Real.log (5 / 4 : ℝ)) :
    ∃ K : ℝ, ∀ (N : ℝ) (D : InfraredShellData) (d : ℕ)
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ)
      (κ ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < infraredScale D j)
      (cΓ : ℕ → ℝ) (ζ : ℕ → ℂ) (A bulk : ℕ → FiniteVolumeJetChart Γ)
      (U₀ : FiniteVolumeJetChart Γ) (B Btail : ℝ) (R : ℕ → ℝ) (last : ℕ),
      let s := infraredScale D
      let T k U := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ ρ (s k) (cΓ k)
        hρ (hs k) (ζ k) (U + A k) r
      let F (k r : ℕ) (f : Fin (r + 1) → ℕ) :=
        finiteVolumeBBFColorChartSum Γ τ κ ρ (s k) (cΓ k) hρ (hs k) (ζ k)
          (finiteVolumeJetBBFUnitPairing Γ τ (g k) (s k) (cΓ k * s k)) f
          (fun _ => bulk k + A k)
      let U := finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀
      1 ≤ N → N ≤ d → (∀ k ≤ last, s k ≤ 1) →
      0 ≤ B → 0 ≤ Btail → (∀ k ≤ last, a ≤ N * s k) →
      ‖U₀ - bulk 0‖ ≤ B * Real.exp (-c * Real.sqrt (N * s 0)) →
      (∀ k < last, ∀ X Y, ‖X‖ ≤ R k → ‖Y‖ ≤ R k →
        ‖T k X - T k Y‖ ≤ 8 * ‖X - Y‖) →
      (∀ k < last, ‖(∑' r, ∑' f, F k r f) - bulk (k + 1)‖ ≤
        B * Real.exp (-c * Real.sqrt (N * s (k + 1)))) →
      (∀ k < last, ∃ M : (r : ℕ) → (Fin (r + 1) → ℕ) → ℝ,
        (∀ r, Summable (M r)) ∧ (∀ r f, 0 ≤ M r f) ∧
        Summable (fun r => ∑' f, M r f) ∧
        (∀ r f, ‖F k r f‖ ≤ (4 / 5 : ℝ) ^ (∑ i, (f i + 2)) * M r f) ∧
        (∑' r, ∑' f, M r f) ≤ Btail) →
      (∀ k ≤ last, ‖bulk k‖ ≤ R k ∧
        ‖bulk k‖ + (B + Btail) * K * Real.exp (-c' * Real.sqrt (N * s k)) ≤ R k) →
      ∀ k ≤ last, ‖U k‖ ≤ R k ∧
        ‖U k - bulk k‖ ≤ (B + Btail) * K * Real.exp (-c' * Real.sqrt (N * s k)) := by
  obtain ⟨K, hK⟩ := criticalPrefixChartWinding_le_of_shells_on_ball Γ a c c' ha hc' hcc'
  refine ⟨K, ?_⟩
  intro N D d τ g κ ρ hρ hs cΓ ζ A bulk U₀ B Btail R last s T F U
    hN hd hscale hB hBtail hstop hinit hresp hwind htail hbulk
  have hinit' : ‖U 0 - bulk 0‖ ≤ (B + Btail) * Real.exp (-c * Real.sqrt (N * s 0)) :=
    hinit.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBtail)
      (Real.exp_pos _).le)
  refine hK N D U bulk T (B + Btail) R last (add_nonneg hB hBtail) hstop hinit'
    (fun _ _ => rfl) hresp ?_ hbulk
  intro k hk
  obtain ⟨M, hM, hm, hsum, hF, hmass⟩ := htail k hk
  have hcap := finiteVolumeBBFGrid_degreeReserve_le_winding d N (s (k + 1))
    hN hd (hs (k + 1)).le (hscale (k + 1) hk)
  have hcap' := hcap.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hdegreeRate) (Real.sqrt_nonneg _)))
  have herror := finiteVolumeBBFGridStep_sub_fullDegree_le Γ d τ (g k) κ ρ (s k) (cΓ k)
    hρ (hs k) (ζ k) (bulk k + A k) M (4 / 5) (by norm_num) (by norm_num) hM hm hsum hF
  change ‖T k (bulk k) - (∑' r, ∑' f, F k r f)‖ ≤ _ at herror
  have htail' := mul_le_mul hcap' hmass (tsum_nonneg fun r => tsum_nonneg (hm r))
    (Real.exp_pos _).le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑' r, ∑' f, F k r f) _).trans
    ((add_le_add (herror.trans htail') (hwind k hk)).trans_eq (by ring))

end TiltedIsing.Impl.RG
