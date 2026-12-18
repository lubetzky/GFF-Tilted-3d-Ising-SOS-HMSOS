-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridWindingFields
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeReserves
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImageLineCap

/-! # Point cost of the physical quotient line through the stop -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- The physical unit line has a uniform weighted point cost at positive
stop `lo`, with the same line normalization as the retained chart. -/
theorem sourcedChart_quotientPoint_uniform {H lo a : ℝ}
    (hH : 1 ≤ H) (hlo : 0 < lo) (ha : 0 < a) :
    ∃ factor : ℝ, 0 < factor ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (D : AdaptedInfraredCutoffData) (k : ℕ) {K c₁ cΓ Cp : ℝ}, 0 ≤ Cp →
      ∀ (g : Fin 2 → ℝ × ℝ → ℂ), SourceRGShellBounds D k K c₁ cΓ g →
      (∀ (l m : JetLeg) (x : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight K (infraredScale D.shell k) x ≤
            Cp * (infraredScale D.shell k) ^ (1 + (l.2.order + m.2.order))) →
      lo ≤ (T.scale : ℝ) * infraredScale D.shell k →
      ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w x, ‖τ w x‖ = 1) →
      ∀ (cg κ : ℝ), 0 < cg → 0 ≤ κ → κ + a * Real.sqrt (Real.sqrt 2) ≤ K →
      let Γ := torusFirstStepModePeriodLattice T
      let s := infraredScale D.shell k
      let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
      ∀ l m, ‖J l m‖ * finiteVolumeJetBBFLineWeight Γ κ s (l.2 - m.2) ≤ (Cp / cg) * factor := by
  obtain ⟨factor, hfactor, hBudget⟩ := windingImagePoint_uniform hH hlo ha
  refine ⟨factor, hfactor, ?_⟩
  intro T hT D k K c₁ cΓ Cp hCp g hg hPoint hStop τ hτ cg κ hcg hκ hK Γ s J l m
  have hK' : κ + 0 + a * Real.sqrt (Real.sqrt 2) ≤ K := by simpa only [add_zero] using hK
  obtain ⟨_, hZero, _, _, hEnvelope⟩ :=
    hBudget T hT D k hCp g hg hPoint hStop τ hτ cg hcg κ 0 hκ le_rfl hK'
  have h := hmsosSampledShell_quotientLine_norm_le_imageEnvelope Γ τ hτ D k hcg g
    (jetWickAdaptedRadius_lt_pi D k) hZero l.1 m.1 l.2 m.2
  exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans
    (hEnvelope l.1 m.1 (l.2 - m.2))

end TiltedIsing.Impl.RG
