-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepCutoff

/-! # Full chart budgets at the selected first-step cutoff -/

public section
namespace TiltedIsing.Impl.Transfer

open Classical Filter Lozenge Dimers TiltedIsing.Impl.RG
open scoped ENNReal Topology

/-- The chart and rooted-budget conditions of the pinned cutoff, including its
upper radius cap. -/
@[expose] def WitnessFirstStepChartEligibility {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (w : LiquidHoneycombWeights) (c : ℝ)
    (dcap : ℝ) (cutoff : TorusFirstStepCutoff) : Prop :=
    ∃ (a ρ₀ u Cg L Kthin Kfat : ℝ),
      cutoff.cutoff.weights = w ∧ cutoff.profile = firstParametersProfile ∧ 0 < a ∧ a ≤ 1 ∧ 0 < ρ₀ ∧ 1 ≤ L ∧
      0 < u ∧ 0 < Cg ∧ 0 < Kthin ∧ 0 < Kfat ∧
      6 * cutoff.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧ cutoff.cutoff.d.1 ≤ dcap ∧
      (∀ (T : RGTorusShape) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff
          (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
        ∀ q : ℝ, 0 ≤ q → q ≤ a → ∀ (P : RGTorusPattern T) (z : ℂ),
          (TorusFirstTreesInputChart.ordinary P).activity cutoff y q (c * Real.exp q) z W B ≤
            ‖z‖ * L ^ (2 * rgTorusPatternSize P)) ∧
      (∀ H : ℝ, 0 < H → ∃ ε₀ R₀ : {x : ℝ // 0 < x}, ∀ ε R : {x : ℝ // 0 < x},
        ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 → ∃ N₀ : ℕ, ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H →
          N₀ ≤ T.scale → ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
            ∃ ch : TorusFirstTreesInputChart P,
              (∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 → (ch.patchMatrix w y).det ≠ 0) ∧
              ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
              ∀ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff
                (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
              ∀ q : ℝ, 0 ≤ q → q ≤ a → ∀ coef : ℂ,
                ‖coef‖ ≤ Real.exp ((freeDimerPressure w / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
                ch.activity cutoff y q (c * Real.exp q) coef W B ≤
                  Real.exp (-(freeDimerPressure w / 2) * rgTorusPatternSize P)) ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
          ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
          let Γm := torusFirstStepModePeriodLattice T
          let τ := (torusFirstStepOrientationCharacter y)⁻¹
          ∃ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γm τ Cg u W B ∧
          ∃ fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
            (∀ P, ((fatChart P).patchMatrix w y).det ≠ 0) ∧
            ∀ q : ℝ, 0 ≤ q → q ≤ a →
              let ordinary (P : RGTorusPattern T) := TorusFirstTreesInputChart.ordinary P
              let thinCoef P := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P *
                rgTorusPatternSourceMultiplier P A
              let fatCoef P := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                rgTorusPatternSourceMultiplier P A
              let thin P := ENNReal.ofReal ((ordinary P).activity cutoff y q (c * Real.exp q) (thinCoef P) W B)
              let fat P := ENNReal.ofReal ((fatChart P).activity cutoff y q (c * Real.exp q) (fatCoef P) W B)
              let v := ENNReal.ofReal (freeDimerPressure w / 16)
              (∀ (P : RGTorusPattern T) (z : ℂ), (ordinary P).activity cutoff y q
                (c * Real.exp q) z W B ≤ ‖z‖ * L^(2*rgTorusPatternSize P)) ∧
              (∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
                (∑' P, if root ∈ rgTorusPatternSupport P then
                  thin P * TiltedIsing.Impl.rootedTreeExpWeight v (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (Kthin * Real.exp (-family.c₀ * Real.rpow β (2/5))) ∧
                (∑' P, if root ∈ rgTorusPatternSupport P then
                  fat P * TiltedIsing.Impl.rootedTreeExpWeight v (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (Kfat * Real.exp (-(3*freeDimerPressure w/32)*D.fatSize β)))

/-- All chart margins and rooted budgets hold for the chosen cutoff itself. -/
theorem witnessFirstStepCutoffFamily_budgets {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) (c : ℝ) (hc : 0 ≤ c)
    (dcap : ℝ) (hdcap : 0 < dcap) (β : ℝ) (ξ : Ξ) (T : RGTorusShape)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    let cutoff := witnessFirstStepCutoffFamily family hparity hexistence c hc dcap hdcap β ξ T w y
    WitnessFirstStepChartEligibility family w c dcap cutoff := by
  exact Classical.choose_spec
    (witnessFirstStep_chartRootedBudgetsAll_radius_of_externalInputs family hparity hexistence
      w c hc dcap hdcap)

/-- Increasing the radius cap preserves every chart and rooted budget on
the same cutoff. -/
theorem WitnessFirstStepChartEligibility.mono_cap
    {Ξ : Type} [TopologicalSpace Ξ] {family : TemperatureIndexedFamily Ξ}
    {w : LiquidHoneycombWeights} {c dcap dcap' : ℝ} {cut : TorusFirstStepCutoff}
    (h : WitnessFirstStepChartEligibility family w c dcap cut) (hcap : dcap ≤ dcap') :
    WitnessFirstStepChartEligibility family w c dcap' cut := by
  obtain ⟨a, ρ, u, Cg, L, Kt, Kf, hw, hprof, ha, ha1, hρ, hL, hu, hCg, hKt, hKf, hsep, hd, hs⟩ := h
  exact ⟨a, ρ, u, Cg, L, Kt, Kf, hw, hprof, ha, ha1, hρ, hL, hu, hCg, hKt, hKf, hsep, hd.trans hcap, hs⟩

/-- All conditions of the selector's fixed-cap specification admit cutoffs
of arbitrarily small positive radius, even at a prescribed weight. -/
theorem witnessFirstStep_chartEligibility_exists_radius_lt
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) (dcap : ℝ) (hdcap : 0 < dcap)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ cut : TorusFirstStepCutoff, WitnessFirstStepChartEligibility family w c dcap cut ∧
      cut.cutoff.d.1 < ε := by
  have hhalf : 0 < ε / 2 := div_pos hε (by norm_num)
  obtain ⟨cut, a, ρ, u, Cg, L, Kt, Kf, hw, hprof, ha, ha1, hρ, hL, hu, hCg, hKt, hKf, hsep, hd, hs⟩ :=
    witnessFirstStep_chartRootedBudgetsAll_radius_of_externalInputs family hparity hexistence
      w c hc (min dcap (ε / 2)) (lt_min hdcap hhalf)
  have h : WitnessFirstStepChartEligibility family w c (min dcap (ε / 2)) cut :=
    ⟨a, ρ, u, Cg, L, Kt, Kf, hw, hprof, ha, ha1, hρ, hL, hu, hCg, hKt, hKf, hsep, hd, hs⟩
  exact ⟨cut, h.mono_cap (min_le_left _ _),
    (hd.trans (min_le_right _ _)).trans_lt (half_lt_self hε)⟩

/-- On a set containing a sequence of distinct weights, the full
eligibility condition permits a weight-indexed selector whose radii have
no positive lower bound. This concerns what the specification forces. -/
theorem witnessFirstStep_chartEligibility_exists_selector_without_radiusFloor
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c : ℝ) (hc : 0 ≤ c) (dcap : ℝ) (hdcap : 0 < dcap)
    (K : Set NormalizedLiquidWeight) (f : ℕ → K)
    (hf : Function.Injective (fun n => (f n).val.toLiquidHoneycombWeights)) :
    ∃ cut : LiquidHoneycombWeights → TorusFirstStepCutoff,
      (∀ w, WitnessFirstStepChartEligibility family w c dcap (cut w)) ∧
      ∀ r : ℝ, 0 < r → ∃ w ∈ K, (cut w.toLiquidHoneycombWeights).cutoff.d.1 < r := by
  let g (n : ℕ) := (f n).val.toLiquidHoneycombWeights
  have hg : Function.Injective g := hf
  let cap (w : LiquidHoneycombWeights) : ℝ := 1 / (((Function.invFun g w : ℕ) : ℝ) + 1)
  have hcuts (w : LiquidHoneycombWeights) :=
    witnessFirstStep_chartEligibility_exists_radius_lt family hparity hexistence
      w c hc dcap hdcap (cap w) (by dsimp [cap]; positivity)
  let cut (w : LiquidHoneycombWeights) := Classical.choose (hcuts w)
  refine ⟨cut, fun w => (Classical.choose_spec (hcuts w)).1, ?_⟩
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hcap : cap (g n) = 1 / ((n : ℝ) + 1) := by
    dsimp only [cap]
    rw [Function.leftInverse_invFun hg n]
  refine ⟨(f n).val, (f n).property, ?_⟩
  change (cut (g n)).cutoff.d.1 < r
  exact (Classical.choose_spec (hcuts (g n))).2.trans (hcap.symm ▸ hn)

end TiltedIsing.Impl.Transfer
