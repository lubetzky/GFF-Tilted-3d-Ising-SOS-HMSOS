-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.JetKernelNorm
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # Unpinned norm for the one-source field kernel -/

public section

namespace TiltedIsing.Impl.RG

noncomputable section

/-- Positions and field labels in all positive even degrees; degree zero is
extracted into the source-only functional. -/
abbrev SourceRGRawSourceIndex :=
  Σ k : ℕ, (Fin (2 * k + 2) → JetLeg) × (Fin (2 * k + 2) → ℤ × ℤ)

/-- Weighted coefficients of a one-source field kernel. With one source
insertion the engineering factor for (2k+2) fermion legs is (s^k).
The spatial factor is the jet position weight and no field position is
pinned. The source is held at a fixed edge. -/
@[expose] noncomputable def sourceRGRawSourceWeight
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) : ℝ :=
  (ρ ^ (2 * i.1 + 2) / (Nat.factorial (2 * i.1 + 2) : ℝ)) *
    s ^ (i.1 + jetWordOrder i.2.1) * jetPositionWeight κ s i.2.2

/-- A fixed `ℓ¹` space of weighted coefficients permits changing the
cutoff scale in the chart without changing the target normed space. -/
abbrev SourceRGRawSourceSpace := lp (fun _ : SourceRGRawSourceIndex => ℂ) 1

/-- Enter the `ℓ¹` chart at a scale whenever the weighted absolute sum
of the raw kernel is finite. -/
@[expose] noncomputable def sourceRGRawSourceChart (κ : ℝ) {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (K : SourceRGRawKernel)
    (hK : Summable fun i : SourceRGRawSourceIndex =>
      sourceRGRawSourceWeight κ ρ s i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖) :
    SourceRGRawSourceSpace :=
  ⟨fun i => (sourceRGRawSourceWeight κ ρ s i : ℂ) * K (2 * i.1 + 2) i.2.1 i.2.2,
    by
      have hw (i : SourceRGRawSourceIndex) : 0 ≤ sourceRGRawSourceWeight κ ρ s i := by
        unfold sourceRGRawSourceWeight jetPositionWeight
        positivity
      apply memℓp_gen
      simpa only [ENNReal.toReal_one, Real.rpow_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw _)] using hK⟩

/-- The chart norm is exactly the total weighted sum over all field
positions and labels. -/
theorem sourceRGRawSourceChart_norm (κ : ℝ) {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (K : SourceRGRawKernel)
    (hK : Summable fun i : SourceRGRawSourceIndex =>
      sourceRGRawSourceWeight κ ρ s i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖) :
    ‖sourceRGRawSourceChart κ hρ hs K hK‖ =
      ∑' i : SourceRGRawSourceIndex,
        sourceRGRawSourceWeight κ ρ s i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ sourceRGRawSourceWeight κ ρ s i := by
    unfold sourceRGRawSourceWeight jetPositionWeight
    positivity
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  apply tsum_congr
  intro i
  change ‖(sourceRGRawSourceWeight κ ρ s i : ℂ) * K (2 * i.1 + 2) i.2.1 i.2.2‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]

/-- Halving the cutoff gains a factor of one half in every sector with
positive engineering or derivative degree. The zero-derivative bilinear
requires separate localization (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawSourceWeight_half_le {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (i : SourceRGRawSourceIndex) (hk : 0 < i.1 + jetWordOrder i.2.1) :
    sourceRGRawSourceWeight κ ρ (s / 2) i ≤ sourceRGRawSourceWeight κ ρ s i / 2 := by
  have hpow : (s / 2) ^ (i.1 + jetWordOrder i.2.1) ≤
      s ^ (i.1 + jetWordOrder i.2.1) / 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : (2 : ℝ) ≤ 2 ^ (i.1 + jetWordOrder i.2.1) :=
      le_self_pow₀ (by norm_num) hk.ne'
    gcongr
  have hspace := jetPositionWeight_scale_mono i.2.2 hκ
    (show s / 2 ≤ s by linarith)
  unfold sourceRGRawSourceWeight
  calc
    _ ≤ (ρ ^ (2 * i.1 + 2) / (Nat.factorial (2 * i.1 + 2) : ℝ)) *
        (s ^ (i.1 + jetWordOrder i.2.1) / 2) * jetPositionWeight κ s i.2.2 := by
      gcongr
      exact (Real.exp_pos _).le
    _ = _ := by ring

end

end TiltedIsing.Impl.RG
