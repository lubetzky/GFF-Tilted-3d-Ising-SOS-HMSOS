-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingKernel
import Mathlib.Tactic

/-! # Circular sampling plateaux at the original engineering scale -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Build the Taylor sampler from a circular plateau family with a
uniform real-offset row bound. The enlargement is
`max 1 ‖A⁻¹‖`, and the spatial weight still uses `infraredScale D k`.
The factor can vary with the shell datum without changing the row
constant. -/
@[expose, instance_reducible] noncomputable def JetSamplingKernel.ofCircularPlateau
    (S : ℝ → (ℝ × ℝ) → ℂ)
    (factor : InfraredShellData → ℝ) (hfactor : ∀ D, 1 ≤ factor D)
    (hcontinuous : ∀ d, 0 < d → Continuous (S d))
    (hdecay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s d : ℝ,
      0 ≤ s → s ≤ d → 0 < d → d ≤ Real.pi / 2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ z : ℝ × ℝ,
        (∑' y : ℤ × ℤ, ‖S d (z - rgIntegerDisplacement y)‖ₑ *
          ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * ‖z - rgIntegerDisplacement y‖)))) ≤
        ENNReal.ofReal C)
    (hexact : ∀ {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (d : ℝ),
      0 < d → R ≤ d → 2 * d < Real.pi → ∀ z : ℂ,
        HasSum (fun y : Fin 2 → ℤ =>
          S d ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
            φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) (φ.value z)) :
    JetSamplingKernel := by
  let d (D : InfraredShellData) (k : ℕ) := factor D * (2 * infraredScale D k)
  have hs (D : InfraredShellData) (k : ℕ) : 0 < infraredScale D k :=
    div_pos D.dStar.property (by positivity)
  have hfd (D : InfraredShellData) : 0 < factor D := zero_lt_one.trans_le (hfactor D)
  have hd (D : InfraredShellData) (k : ℕ) : 0 < d D k :=
    mul_pos (hfd D) (mul_pos (by norm_num) (hs D k))
  refine ⟨fun D k => S (d D k), d, fun D k => 2 * d D k < Real.pi,
    ?_, fun D k => hcontinuous _ (hd D k), ?_, ?_⟩
  · intro D h0 k
    apply lt_of_le_of_lt _ h0
    have hscale : infraredScale D k ≤ infraredScale D 0 := by
      simpa [infraredScale] using infraredScale_le_dStar D k
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscale (by norm_num)) (hfd D).le) (by norm_num)
  · obtain ⟨C, c, hC, hc, hb⟩ := hdecay
    refine ⟨C, c, hC, hc, ?_⟩
    intro D k hchart
    have hsd : infraredScale D k ≤ d D k := by
      calc
        _ ≤ 2 * infraredScale D k := by linarith [hs D k]
        _ ≤ d D k := by
          simpa only [one_mul, d] using
            mul_le_mul_of_nonneg_right (hfactor D) (mul_nonneg (by norm_num) (hs D k).le)
    exact hb _ _ (hs D k).le hsd (hd D k) (by linarith)
  · intro R α φ D k hchart hR _ z
    exact hexact φ _ (hd D k) hR hchart z

end TiltedIsing.Impl.RG
