-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepCutoffBudgets

/-! # Zero-source specialization of the selected first-step budgets -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Classical Filter Lozenge Dimers TiltedIsing.Impl.RG
open scoped ENNReal Topology

/-- The source multiplier is one when every edge source vanishes. -/
theorem witnessSourceMultiplier_zero {T : RGTorusShape} (P : RGTorusPattern T) :
    rgTorusPatternSourceMultiplier P (fun _ => 0) = 1 := by
  simp [rgTorusPatternSourceMultiplier]

/-- The selected cutoff's ordinary rooted budgets, specialized to zero source. -/
theorem witnessFirstStepCutoff_zeroSourceBudgets {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) (c : ℝ) (hc : 0 ≤ c)
    (dcap : ℝ) (hdcap : 0 < dcap) (β₀ : ℝ) (ξ₀ : Ξ) (T₀ : RGTorusShape)
    (w : LiquidHoneycombWeights) (y₀ : Fin 3 → ℂ) :
    let cut := witnessFirstStepCutoffFamily family hparity hexistence c hc dcap hdcap β₀ ξ₀ T₀ w y₀
    ∃ a Cg u Kthin Kfat : ℝ, 0 < a ∧ 0 < Kthin ∧ 0 < Kfat ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
          ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∃ W B, TorusFirstStepCorrectGramRepresentation cut.cutoff
              (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B ∧
            ∃ fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
            (∀ P, ((fatChart P).patchMatrix w y).det ≠ 0) ∧
            ∀ q : ℝ, 0 ≤ q → q ≤ a →
            ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
              (∑' P, if root ∈ rgTorusPatternSupport P then
                ENNReal.ofReal ((TorusFirstTreesInputChart.ordinary P).activity cut y q
                  (c * Real.exp q) (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P) W B) *
                  TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w / 16))
                    (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (Kthin * Real.exp (-family.c₀ * Real.rpow β (2/5))) ∧
              (∑' P, if root ∈ rgTorusPatternSupport P then
                ENNReal.ofReal ((fatChart P).activity cut y q (c * Real.exp q)
                  (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P) W B) *
                  TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w / 16))
                    (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (Kfat * Real.exp (-(3*freeDimerPressure w/32)*D.fatSize β)) := by
  obtain ⟨a, ρ, u, Cg, L, Kt, Kf, hw, hp, ha, ha1, hρ, hL, hu, hCg, hKt, hKf,
    hsep, hcap, hord, hfat, hbud⟩ :=
      witnessFirstStepCutoffFamily_budgets family hparity hexistence c hc dcap hdcap β₀ ξ₀ T₀ w y₀
  refine ⟨a, Cg, u, Kt, Kf, ha, hKt, hKf, ?_⟩
  filter_upwards [hbud] with β hβall
  dsimp only
  intro hβ
  obtain ⟨N₀, hN⟩ := hβall hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ
  obtain ⟨C, hC⟩ := hN ξ hξ
  refine ⟨C, ?_⟩
  intro T hT hscale y hy0 hy1 hy2
  obtain ⟨W, B, hrep, charts, hdet, hcharts⟩ :=
    hC T hT hscale y hy0 hy1 hy2 (fun _ => 0) (by intro e; simpa using hρ.le)
  refine ⟨W, B, hrep, charts, hdet, ?_⟩
  intro q hq hqa root
  obtain ⟨_, hrates⟩ := hcharts q hq hqa
  simpa only [witnessSourceMultiplier_zero, mul_one] using hrates root

end TiltedIsing.Impl.Transfer
