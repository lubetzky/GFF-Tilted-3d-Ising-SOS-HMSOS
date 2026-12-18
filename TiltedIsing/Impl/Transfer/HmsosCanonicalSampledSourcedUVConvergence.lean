-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceUniformConvergence
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceRadius
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFastRows
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformExterior
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn

/-! # Absolute UV convergence on the already selected compact first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Grassmann Filter
open scoped Classical Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- A selected compact physical first step admits a common smaller UV
disc. Use a positive probe activity for the convergence test, then
transport the order sums to the actual activity on the same covariance.
The radius and size threshold require no new choice of matched member
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledSourcedUVConvergence_of_compactFirstStep
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (p c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (hPressure : ∀ v ∈ W, p ≤ freeDimerPressure v.toLiquidHoneycombWeights) :
    ∃ r : ℝ, 0 < r ∧
    ∀ᶠ β in atTop, ∀ _hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (_hξ : ξ ∈ D.parameterRange) (v : W)
        (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ (S : LastModeMovingCoordinates T y),
        S.family = (F.exactZero v).toFast →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol (F.cut v).cutoff.weights →
      ∀ {n : ℕ} (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
        (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r / ((E.card : ℝ) + 1) →
        let V := lastModeSampledSourceSpatialInput D β ξ hT (F.cut v) y c out
          (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E A)
        let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
        let log := firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (externalCovarianceFunctional C) V)
        ∀ U, Summable (fun j => ‖(monomialBasis n).coord U (log j)‖) := by
  obtain ⟨M, b, hM, hb, hexterior⟩ :=
    witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey firstParametersProfile.support
  let d := F.constants.scale
  have hd : 0 < d := F.constants.scale_pos
  let cost := Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d
  have hcost : 0 < cost := by dsimp only [cost]; positivity
  let t := min c ((p / 32) / cost)
  have ht : 0 < t := lt_min hc (div_pos (by positivity) hcost)
  have hmargin : t * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d ≤ p / 32 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (Real.exp 1)]
    change t * cost ≤ p / 32
    exact (le_div_iff₀ hcost).mp (min_le_right _ _)
  have hs (v : W) : (F.exactZero v).s₀.val = F.s.val := congrArg Subtype.val (F.s_eq v)
  obtain ⟨Cfast, _, _, hCfast, _, _, hfast, _⟩ :=
    witnessMovingFastAndWeightedMass_uniform W hW (fun v => (F.exactZero v).toFast)
      F.s.val 3 1 F.s.property (by norm_num) one_pos (fun v => (hs v).ge) F.chart_eq
      (fun v n k => by
        have hn : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three v.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  obtain ⟨r, _, hr, _, hlog⟩ := lastMode_sampledSourceLog_uniform_of_cutoffInterval D hexistence hparity
    W (id : W → W) (fun v => (F.exactZero v).toFast) F.cut d d t hd ht.le
    (fun v => ⟨(F.cut_eq v).1, (F.cut_eq v).2.1, (F.cut_eq v).2.2.ge, (F.cut_eq v).2.2.le⟩)
    p M b hp hM hb hPressure (fun w _ => hexterior w.toLiquidHoneycombWeights) hmargin
    Cfast F.constants.rowExponent F.constants.rowMass hCfast F.constants.rowExponent_pos
    F.constants.rowMass_pos (fun v z k _ => hfast v z k) F.fastRows
  refine ⟨r, hr, ?_⟩
  filter_upwards [hlog] with β hlog hβ
  obtain ⟨N, hlog⟩ := hlog hβ
  refine ⟨N, ?_⟩
  intro ξ hξ v T hT hN y hy S hFamily hMu n out E A hA
  have hSum := (hlog ξ hξ T hT hN v y hy S hFamily hMu out E A hA).1
  exact S.sourceLog_summable_of_radius β ξ hT (F.cut v) c t ht.ne' out
    (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
    (torusFirstStepProjectSources T E A) hSum

end TiltedIsing.Impl.Transfer
