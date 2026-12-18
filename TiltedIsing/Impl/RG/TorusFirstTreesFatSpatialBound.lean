-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatChartSelection
public import TiltedIsing.Impl.RG.TorusFirstTreesFatRootedBound
import Mathlib.Tactic

/-! # Pinned spatial activity of the actual selected torus fat chart

The pin fixes one external leg and its quotient position. Each other
external position is summed around that leg's own column centre.
The completed occurrence envelope retains the factors needed when tree
endpoints are deleted (Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped BigOperators ENNReal Topology

/-- Fat-node activity with one external leg pinned. The variables of
the kernels here are displacements from the individual column centres.
The supremum in the pin position is unchanged by this translation.
-/
noncomputable def torusFirstTrees_fatChartActivity
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (ζ : FirstParametersProfile) (d a c : ℝ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (coefficient det : ℂ)
    (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ) : ℝ≥0∞ :=
  let θ := τ.compAddMonoidHom Γ.subtype
  let white := infraredTwistedPeriodization Γ θ
    (firstIntegrationExternalKernel D.weights ζ.toFun (2 * d) 0)
  let black i := infraredTwistedPeriodization Γ θ
    (firstBalanceBlackKernel S D.weights ζ.toFun (2 * d) i)
  ⨆ (leg : Fin n ⊕ Fin n) (root : HexCoord ⧸ Γ), ENNReal.ofReal
    (‖coefficient / det‖ *
      ((∏ i, torusFirstTreesSpatialLegFactor Γ a (c * Real.sqrt d)
        ‖W (selectedPatchFourierCoord (-S.white i))‖ 0 white
        (decide (leg = Sum.inl i)) root) *
      (∏ i, torusFirstTreesSpatialLegFactor Γ a (c / Real.sqrt d)
        ‖B (firstNodePatchForm S D.weights i)‖ 0 (black i)
        (decide (leg = Sum.inr i)) root)))

/-- The centered sum dominates every pin of a transformed chart. -/
theorem torusFirstTrees_fatChartActivity_le_envelope
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (ζ : FirstParametersProfile) (d a c : ℝ) (hc : 0 ≤ c)
    {n t : ℕ} (S : SelectedPatchSupport n t) (coefficient det : ℂ)
    (W : (ℤ × ℤ) → TorusFirstStepCorrectGramSpace Γ τ)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace Γ τ) :
    torusFirstTrees_fatChartActivity D Γ τ ζ d a c S coefficient det W B ≤
      ENNReal.ofReal (torusFirstTrees_fatChartEnvelope D Γ τ ζ d a c S coefficient det W B) := by
  unfold torusFirstTrees_fatChartActivity
  refine iSup_le fun leg => iSup_le fun root => ENNReal.ofReal_le_ofReal ?_
  unfold torusFirstTrees_fatChartEnvelope firstNodeCompletedEnvelope
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hn (s gram : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ gram)
      (ker : (ℤ × ℤ) ⧸ Γ → ℂ) (pin : Bool) :
      0 ≤ torusFirstTreesSpatialLegFactor Γ a s gram 0 ker pin root := by
    cases pin
    · exact add_nonneg (torusFirstTreesSpatialOccurrenceCost_nonneg Γ a s hs 0 ker) hg
    · unfold torusFirstTreesSpatialLegFactor torusFirstTreesSpatialOccurrenceValue
      simp only [ite_true]
      positivity
  have hle (s gram : ℝ) (hs : 0 ≤ s)
      (ker : (ℤ × ℤ) ⧸ Γ → ℂ) (pin : Bool) :
      torusFirstTreesSpatialLegFactor Γ a s gram 0 ker pin root ≤
        max 1 (s * firstStepTorusWeightedNorm Γ a ker + max 1 gram) := by
    have heq : torusFirstTreesSpatialOccurrenceCost Γ a s 0 ker =
        s * firstStepTorusWeightedNorm Γ a ker := by
      simp only [torusFirstTreesSpatialOccurrenceCost, firstStepTorusWeightedNorm,
        sub_zero, Finset.mul_sum]
    apply le_trans _ (le_max_right _ _)
    rw [← heq]
    cases pin
    · exact add_le_add_right (le_max_right 1 gram) _
    · exact (torusFirstTreesSpatialOccurrenceValue_le_cost Γ a s hs 0 ker root).trans
        (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 gram)))
  have hW : 0 ≤ c * Real.sqrt d := mul_nonneg hc (Real.sqrt_nonneg _)
  have hB : 0 ≤ c / Real.sqrt d := div_nonneg hc (Real.sqrt_nonneg _)
  apply mul_le_mul
  · apply Finset.prod_le_prod₀ (fun i _ => hn _ _ hW (norm_nonneg _) _ _)
    intro i _
    exact hle _ _ hW _ _
  · apply Finset.prod_le_prod₀ (fun i _ => hn _ _ hB (norm_nonneg _) _ _)
    intro i _
    unfold torusFirstTrees_fatBlackCost
    convert hle _ _ hB _ _ using 2 <;> ring
  · exact Finset.prod_nonneg fun i _ => hn _ _ hB (norm_nonneg _) _ _
  · exact Finset.prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)

/-- The actual selected fat activity has a rooted sum of order
(exp(-3P B_eta/32)), including the torus entropy correction.
The selected witnesses identify the whole activity on nonzero fat
inputs and the zero activity at a zero fat coefficient. -/
theorem torusFirstTrees_actualFatSpatialRootedSum_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cutoff : TorusFirstStepCutoff) (a ρ₀ u Cg K : ℝ),
      cutoff.cutoff.weights = w ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < u ∧ 0 < Cg ∧ 0 < K ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
            (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
            ∃ activity : RGTorusPattern T → ℝ≥0∞,
              (∀ P, C.torusFatPart T hT P = 0 → activity P = 0) ∧
              (∀ P, C.torusFatPart T hT P ≠ 0 →
                ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
                  ∃ (hB : Set.range S.black =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
                    (hW : Set.range S.white =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
                    n = P.1.card ∧
                    ∃ W B,
                    TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B ∧
                    let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                      rgTorusPatternSourceMultiplier P A
                    activity P = torusFirstTrees_fatChartActivity cutoff.cutoff Γ τ cutoff.profile
                      cutoff.cutoff.d.1 a c S coef det W B) ∧
              ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
                (∑' P, if root ∈ rgTorusPatternSupport P then
                  activity P * TiltedIsing.Impl.rootedTreeExpWeight
                    (ENNReal.ofReal (freeDimerPressure w / 16)) (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (K * Real.exp (-(3 * freeDimerPressure w / 32) * D.fatSize β)) := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  obtain ⟨cutoff, a, ρ₀, u, Cg, hw, _, ha, hρ₀, hu, hCg, hsep, hGram, hmargin⟩ :=
    torusFirstTrees_actualFatChartMargin_of_externalInputs D hparity hexistence w c hc
  obtain ⟨K, hK, hroot⟩ := torusFirstTrees_fatRootedSum_expBound_of_sizeEnvelope
    D (p/2) (p/16) (by positivity) (by positivity) (by linarith)
  refine ⟨cutoff, a, ρ₀, u, Cg, K, hw, ha, hρ₀, hu, hCg, hK, ?_⟩
  filter_upwards [hmargin, hroot] with β hmargin hroot
  intro hβ
  obtain ⟨N, hselect⟩ := hmargin hβ
  obtain ⟨M, hroot⟩ := hroot hβ
  refine ⟨max N M, ?_⟩
  intro ξ hξ C T hT hTlarge y hy0 hy1 hy2 A hA Γ inst τ hτ
  let chosen P (hP : C.torusFatPart T hT P ≠ 0) :=
    hselect ξ hξ C T hT ((le_max_left _ _).trans hTlarge) P hP
  have hchoice (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ value : ℝ≥0∞, value ≤ ENNReal.ofReal (Real.exp (-(p/2) * rgTorusPatternSize P)) ∧
        ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
          ∃ (hB : Set.range S.black =
              ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
            (hW : Set.range S.white =
              ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
            n = P.1.card ∧ ∃ W B,
            TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B ∧
            let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
            let det := (rgTorusPatchMatrix ST
              (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
            let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
              rgTorusPatternSourceMultiplier P A
            value = torusFirstTrees_fatChartActivity cutoff.cutoff Γ τ cutoff.profile
              cutoff.cutoff.d.1 a c S coef det W B := by
    obtain ⟨x, z, n, t, S, hB, hW, hn, _, _, h⟩ := chosen P hP
    obtain ⟨W, B, hgram⟩ := hGram Γ τ hτ
    have hb := h y hy0 hy1 hy2 A hA Γ τ hτ W B hgram
    refine ⟨_, ?_, x, z, n, t, S, hB, hW, hn, W, B, hgram, rfl⟩
    apply (torusFirstTrees_fatChartActivity_le_envelope _ _ _ _ _ _ _ hc _ _ _ _ _).trans
    apply ENNReal.ofReal_le_ofReal
    apply hb.trans_eq
    rw [hn]
    congr 1
    dsimp [p, rgTorusPatternSize]
    ring
  let activity (P : RGTorusPattern T) : ℝ≥0∞ :=
    if hP : C.torusFatPart T hT P ≠ 0 then Classical.choose (hchoice P hP) else 0
  have hzero (P : RGTorusPattern T) (hP : C.torusFatPart T hT P = 0) :
      activity P = 0 := by simp [activity, hP]
  have hpoint (P : RGTorusPattern T) :
      activity P ≤ ENNReal.ofReal (Real.exp (-(p/2) * rgTorusPatternSize P)) := by
    by_cases hP : C.torusFatPart T hT P ≠ 0
    · simpa only [activity, dif_pos hP] using (Classical.choose_spec (hchoice P hP)).1
    · rw [hzero P (not_not.mp hP)]
      exact bot_le
  refine ⟨activity, hzero, ?_, ?_⟩
  · intro P hP
    simpa only [activity, dif_pos hP] using (Classical.choose_spec (hchoice P hP)).2
  · intro root
    apply (hroot ξ hξ C T hT ((le_max_right _ _).trans hTlarge)
      activity hzero hpoint root).trans_eq
    have hrate : -(p/2 - 2*(p/16)) / 4 = -(3*p/32) := by ring
    rw [hrate]

/-- The centered activity of each selected fat cover obeys the same rooted
rate as the pinned activity. The centered product keeps all fast and external
choices at unmarked vertices, including those with no external leg. -/
theorem torusFirstTrees_actualFatCenteredRootedSum_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cutoff : TorusFirstStepCutoff) (a ρ₀ u Cg K : ℝ),
      cutoff.cutoff.weights = w ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < u ∧ 0 < Cg ∧ 0 < K ∧
      6 * cutoff.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
            (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
            ∃ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B ∧
            ∃ activity : RGTorusPattern T → ℝ≥0∞,
              (∀ P, C.torusFatPart T hT P = 0 → activity P = 0) ∧
              (∀ P, C.torusFatPart T hT P ≠ 0 →
                ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
                  ∃ (hB : Set.range S.black =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
                    (hW : Set.range S.white =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
                    n = P.1.card ∧
                    (∀ p : Fin t, ∃ V : Finset HexCoord,
                      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                      ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                    (rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T x z P S hB hW)
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0 ∧
                    let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                      rgTorusPatternSourceMultiplier P A
                    activity P = ENNReal.ofReal (torusFirstTrees_fatChartEnvelope cutoff.cutoff Γ τ cutoff.profile
                      cutoff.cutoff.d.1 a c S coef det W B)) ∧
              ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
                (∑' P, if root ∈ rgTorusPatternSupport P then
                  activity P * TiltedIsing.Impl.rootedTreeExpWeight
                    (ENNReal.ofReal (freeDimerPressure w / 16)) (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (K * Real.exp (-(3 * freeDimerPressure w / 32) * D.fatSize β)) := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  obtain ⟨cutoff, a, ρ₀, u, Cg, hw, _, ha, hρ₀, hu, hCg, hsep, hGram, hmargin⟩ :=
    torusFirstTrees_actualFatChartMargin_of_externalInputs D hparity hexistence w c hc
  obtain ⟨K, hK, hroot⟩ := torusFirstTrees_fatRootedSum_expBound_of_sizeEnvelope
    D (p/2) (p/16) (by positivity) (by positivity) (by linarith)
  refine ⟨cutoff, a, ρ₀, u, Cg, K, hw, ha, hρ₀, hu, hCg, hK, hsep, ?_⟩
  filter_upwards [hmargin, hroot] with β hmargin hroot
  intro hβ
  obtain ⟨N, hselect⟩ := hmargin hβ
  obtain ⟨M, hroot⟩ := hroot hβ
  refine ⟨max N M, ?_⟩
  intro ξ hξ C T hT hTlarge y hy0 hy1 hy2 A hA Γ inst τ hτ
  obtain ⟨W, B, hgram⟩ := hGram Γ τ hτ
  refine ⟨W, B, hgram, ?_⟩
  let chosen P (hP : C.torusFatPart T hT P ≠ 0) :=
    hselect ξ hξ C T hT ((le_max_left _ _).trans hTlarge) P hP
  have hchoice (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ value : ℝ≥0∞, value ≤ ENNReal.ofReal (Real.exp (-(p/2) * rgTorusPatternSize P)) ∧
        ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
          ∃ (hB : Set.range S.black =
              ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
            (hW : Set.range S.white =
              ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
            n = P.1.card ∧
            (∀ p : Fin t, ∃ V : Finset HexCoord,
              Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                  (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
              ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
            (rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T x z P S hB hW)
              (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0 ∧
            let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
            let det := (rgTorusPatchMatrix ST
              (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
            let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
              rgTorusPatternSourceMultiplier P A
            value = ENNReal.ofReal (torusFirstTrees_fatChartEnvelope cutoff.cutoff Γ τ cutoff.profile
              cutoff.cutoff.d.1 a c S coef det W B) := by
    obtain ⟨x, z, n, t, S, hB, hW, hn, hcharts, hdet, h⟩ := chosen P hP
    have hb := h y hy0 hy1 hy2 A hA Γ τ hτ W B hgram
    refine ⟨_, ?_, x, z, n, t, S, hB, hW, hn, hcharts, hdet y hy0 hy1 hy2, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    apply hb.trans_eq
    rw [hn]
    congr 1
    dsimp [p, rgTorusPatternSize]
    ring
  let activity (P : RGTorusPattern T) : ℝ≥0∞ :=
    if hP : C.torusFatPart T hT P ≠ 0 then Classical.choose (hchoice P hP) else 0
  have hzero (P : RGTorusPattern T) (hP : C.torusFatPart T hT P = 0) :
      activity P = 0 := by simp [activity, hP]
  have hpoint (P : RGTorusPattern T) :
      activity P ≤ ENNReal.ofReal (Real.exp (-(p/2) * rgTorusPatternSize P)) := by
    by_cases hP : C.torusFatPart T hT P ≠ 0
    · simpa only [activity, dif_pos hP] using (Classical.choose_spec (hchoice P hP)).1
    · rw [hzero P (not_not.mp hP)]
      exact bot_le
  refine ⟨activity, hzero, ?_, ?_⟩
  · intro P hP
    simpa only [activity, dif_pos hP] using (Classical.choose_spec (hchoice P hP)).2
  · intro root
    apply (hroot ξ hξ C T hT ((le_max_right _ _).trans hTlarge)
      activity hzero hpoint root).trans_eq
    have hrate : -(p/2 - 2*(p/16)) / 4 = -(3*p/32) := by ring
    rw [hrate]

end TiltedIsing.Impl.RG

/-!
## `torusFirstTrees_actualFatSpatialRootedSum_le_of_externalInputs`

```lean
theorem torusFirstTrees_actualFatSpatialRootedSum_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cutoff : TorusFirstStepCutoff) (a ρ₀ u Cg K : ℝ),
      cutoff.cutoff.weights = w ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < u ∧ 0 < Cg ∧ 0 < K ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
            (τ : AddChar (ℤ × ℤ) ℂ), (∀ v, ‖τ v‖ = 1) →
            ∃ activity : RGTorusPattern T → ℝ≥0∞,
              (∀ P, C.torusFatPart T hT P = 0 → activity P = 0) ∧
              (∀ P, C.torusFatPart T hT P ≠ 0 →
                ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
                  ∃ (hB : Set.range S.black =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
                    (hW : Set.range S.white =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
                    n = P.1.card ∧
                    ∃ W B,
                    TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B ∧
                    let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                      rgTorusPatternSourceMultiplier P A
                    activity P = torusFirstTrees_fatChartActivity cutoff.cutoff Γ τ cutoff.profile
                      cutoff.cutoff.d.1 a c S coef det W B) ∧
              ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
                (∑' P, if root ∈ rgTorusPatternSupport P then
                  activity P * TiltedIsing.Impl.rootedTreeExpWeight
                    (ENNReal.ofReal (freeDimerPressure w / 16)) (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (K * Real.exp (-(3 * freeDimerPressure w / 32) * D.fatSize β))
```

* `hparity` and `hexistence` are the honeycomb-parity and free-liquid law-existence inputs. `w` fixes the
  normalized liquid weights and `c` is the nonnegative field-degree weight.
* The cutoff, spatial exponent, radius, Gram parameters and rate constant
  precede β. The scale threshold may depend on β and precedes the torus.
* `y 0 = 1` is source orientation `y₁ = 1`. The other edge phases and
  the ambient character are unitary. Every source lies in the fixed-radius polydisc.
* The activity on a nonzero fat input is the pinned spatial chart activity
  with the actual labelled scalar and quotient patch determinant. `S`,
  `hB` and `hW` determine the quotient patch support. The Gram vectors
  carry their corrected representation in the public conclusion.
* The support-root sum carries the reserved size weight and the rate
  in `D.fatSize β` (the source's minimum fat size).
-/
