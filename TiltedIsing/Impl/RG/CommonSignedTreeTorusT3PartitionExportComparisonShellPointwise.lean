-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUniformImage
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerShell

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The sampled shell controls give a lattice point bound with the exact
derivative power used by the stopped prefix. The rate and coefficient are
fixed at the inverse-chart cap before the shell and its two legs. -/
theorem s8Stopped_pairingPointwise_of_sampledShellBounds
    {I K : ℝ} (hI : 1 ≤ I) (hK : 0 < K) :
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (j : ℕ) {c₁ cΓ : ℝ} {g : Fin 2 → (ℝ × ℝ) → ℂ},
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi →
      SourceRGShellBounds D j K c₁ cΓ g →
      ∀ (κ : ℝ), κ ≤ rate → ∀ l m : JetLeg × (ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value l m‖ *
          jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - m.2) ≤
          C * c₁ * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order)) := by
  obtain ⟨C, rate, hC, hRate, hPoint⟩ :=
    sourceRGShellBounds_pointwise_uniform_of_inverseCap I K hI hK
  refine ⟨C, rate, hC, hRate, ?_⟩
  intro D hD j c₁ cΓ g hMargin hShell κ hκ l m
  obtain ⟨hControl⟩ := hShell.1.2
  let s := infraredScale D.shell j
  let x := l.2 - m.2
  let n := l.1.2.order + m.1.2.order
  have hC₁ := hControl.line_pos
  have hs : 0 < s := hControl.scale_pos
  have hBound : 0 ≤ C * c₁ * s ^ (1 + n) := by positivity
  change ‖jetKernelOneStepShellPairing (jetShellMultiplierJets
    (fun w => jetShellInverseDensity 1 (g w))) l m‖ * jetKernelOneStepLineWeight κ s x ≤ _
  by_cases hActive : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · let w := infraredLabelFlavor l.1.1
    change ‖(if _ then _ else 0 : ℂ)‖ * _ ≤ _
    rw [ite_eq_left hActive]
    change ‖jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u))
      l.1.2 m.1.2 w x‖ * _ ≤ _
    rw [jetShellJetSymbol_inverse g w l.1.2 m.1.2 x]
    have hx : ‖rgIntegerDisplacement x‖ ≤ momentumNorm (x.1, x.2) := by
      simpa [rgIntegerDisplacement] using momentumProductNorm_le (x.1, x.2)
    have hExp : Real.exp (-rate * Real.sqrt (s * momentumNorm (x.1, x.2))) *
        jetKernelOneStepLineWeight κ s x ≤ 1 := by
      unfold jetKernelOneStepLineWeight
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hPrice := (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hs.le)) hRate.le)
      linarith only [hPrice]
    calc
      _ ≤ (C * c₁ * s ^ (1 + n) * Real.exp (-rate * Real.sqrt (s * momentumNorm (x.1, x.2)))) *
          jetKernelOneStepLineWeight κ s x := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        simpa only [n, ← Nat.add_assoc] using hPoint D hD j c₁ cΓ g hMargin hShell w l.1.2 m.1.2
          (x.1, x.2)
      _ ≤ C * c₁ * s ^ (1 + n) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right hBound hExp
  · simpa only [jetKernelOneStepShellPairing, ite_eq_right hActive, norm_zero, zero_mul] using hBound

end TiltedIsing.Impl.RG.Packet3
