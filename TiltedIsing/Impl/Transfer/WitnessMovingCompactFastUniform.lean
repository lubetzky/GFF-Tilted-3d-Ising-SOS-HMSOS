-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastMass
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactPlateau
public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationUniform
import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationCompact
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastJets
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCutoffJets

/-! # Common weighted fast mass for the actual compact liquid family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The compact matched first step has one fast symbol bound and one weighted planar row bound. The
common lower scale and bare Gevrey constants are the quantitative data of
the witnessed liquid family. All summability and fast-mass constants
precede both the weight and the moving parameter (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem witnessMovingFastAndWeightedMass_uniform_of_indexedCharts {ι : Type*}
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (weight : ι → K) (family : ι → DressedDispersionSourceFastFamily)
    (s N R : ℝ) (hs : 0 < s) (hN : 0 < N) (hR : 0 < R)
    (hscale : ∀ i, s ≤ (family i).s₀.1)
    (hchart : ∀ i, (family i).source.chart =
      kasteleynFamilyChart (weight i).val.toLiquidHoneycombWeights)
    (hbare : ∀ (w : K) n k,
      ‖iteratedFDeriv ℝ n (kasteleynSymbol w.val.toLiquidHoneycombWeights) k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2) :
    ∃ C a M : ℝ, 0 < C ∧ 0 < a ∧ 0 < M ∧
      (∀ i z k, ‖movingFastCovarianceSymbol (sourceFastSetup (family i) z) k‖ ≤ C) ∧
      ∀ i z,
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖dressedSourceFastSpatialMatrixElement (family i) z x‖) ∧
      firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family i) z) ≤ M := by
  have hμ (i : ι) (z : DressedSourceParameter (family i).toSmall.s₀.1 (family i).toSmall.bStar) :
      (sourceFastSetup (family i) z).mu = kasteleynSymbol (weight i).val.toLiquidHoneycombWeights := by
    funext k
    change (family i).source.chart.D.μ (physicalPlaneToComplex k) = _
    simpa only [hchart i, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane (weight i).val.toLiquidHoneycombWeights k
  have hp (i : ι) : Complex.equivRealProd ((family i).source.chart.p 0) =
      liquidRootPlus (weight i).val.toLiquidHoneycombWeights := by
    simp [hchart i, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd]
  have hm (i : ι) : Complex.equivRealProd ((family i).source.chart.p 1) =
      liquidRootMinus (weight i).val.toLiquidHoneycombWeights := by
    simp [hchart i, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd]
  obtain ⟨δ,hδ,hplateau⟩ :=
    witnessMoving_symbolSublevel_uniform_of_indexedCharts K hK weight family s hs hscale hμ hp hm
  have hχ := witnessMovingCutoff_gevrey_uniform family s hs hscale honeycombShellCutoff
    honeycombShellCutoff_gevreyTwo (fun i => by simp [hchart i, kasteleynFamilyChart])
  obtain ⟨hsmooth,A,B,hA,hB,hjets⟩ := witnessMovingFast_coordinateJets_of_cutoffAndPlateau
    family N R δ hN hR hδ (fun i z n k => by rw [hμ i z]; exact hbare (weight i) n k) hχ hplateau
  obtain ⟨a, M, ha, hM, hmass⟩ :=
    witnessMovingFastWeightedMass_of_coordinateJets family A B hA hB hsmooth
      (fun w z k _ m n => hjets w z k m n)
  refine ⟨A, a, M, hA, ha, hM, fun w z k => ?_, hmass⟩
  simpa [shellMultiPartial, shellPartialXIterate, shellPartialYIterate] using hjets w z k 0 0

/-- Common fast-symbol and weighted row bounds for a family indexed by
its compact set of weights. -/
theorem witnessMovingFastAndWeightedMass_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (family : K → DressedDispersionSourceFastFamily)
    (s N R : ℝ) (hs : 0 < s) (hN : 0 < N) (hR : 0 < R)
    (hscale : ∀ w, s ≤ (family w).s₀.1)
    (hchart : ∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (hbare : ∀ (w : K) n k,
      ‖iteratedFDeriv ℝ n (kasteleynSymbol w.val.toLiquidHoneycombWeights) k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2) :
    ∃ C a M : ℝ, 0 < C ∧ 0 < a ∧ 0 < M ∧
      (∀ w z k, ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ C) ∧
      ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family w) z) ≤ M :=
  witnessMovingFastAndWeightedMass_uniform_of_indexedCharts
    K hK id family s N R hs hN hR hscale hchart hbare

/-- The compact matched first step has one weighted planar fast bound. The
common lower scale and bare Gevrey constants are the quantitative data of
the witnessed liquid family. All summability and fast-mass constants
precede both the weight and the moving parameter (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem witnessMovingFastWeightedMass_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (family : K → DressedDispersionSourceFastFamily)
    (s N R : ℝ) (hs : 0 < s) (hN : 0 < N) (hR : 0 < R)
    (hscale : ∀ w, s ≤ (family w).s₀.1)
    (hchart : ∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (hbare : ∀ (w : K) n k,
      ‖iteratedFDeriv ℝ n (kasteleynSymbol w.val.toLiquidHoneycombWeights) k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family w) z) ≤ M := by
  obtain ⟨_, a, M, _, ha, hM, _, hmass⟩ :=
    witnessMovingFastAndWeightedMass_uniform K hK family s N R hs hN hR hscale hchart hbare
  exact ⟨a, M, ha, hM, hmass⟩

/-- Compact-weight moving witness estimate using the matched first-step class,
the common exterior and pressure bounds, and the uniform bare-symbol jets.
The fast weighted mass is derived from the matched family.

Statement (§5.5.2 [`sec:finite-volume-sources`]; Proposition 5.46 [`prop:witness-first-integration`]).
* `K` is compact in the normalized liquid coordinates.
* `family` and `cut` carry the common matched class and its exterior plateau
  at radius `A * s₀`. The Kasteleyn chart and its common bare-symbol jets
  specify the actual bare zeros and chart profile.
* The pressure floor and exterior bounds precede the weight quantifier.
  The scale cap pays the ordinary and marked fat-chart costs.
* The conclusion chooses the norm and decay constants before the weight,
  shape, twist, root and witness threshold, and includes the scalar term
  and noncontractible supports. -/
theorem witnessMovingFirstIntegrationCompact_of_uniformKasteleynInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (family : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
    (A s₀ bStar c : ℝ) (hc : 0 < c)
    (hclass : WitnessMovingCompactClassInputs K family cut A s₀ bStar (2 * Real.exp 1 * c))
    (hchart : ∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (N R : ℝ) (hN : 0 < N) (hR : 0 < R)
    (hbare : ∀ (w : K) n k,
      ‖iteratedFDeriv ℝ n (kasteleynSymbol w.val.toLiquidHoneycombWeights) k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ w : NormalizedLiquidWeight, w ∈ K → ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤
        M * d ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt (A * s₀) ≤ p / 32) :
    WitnessMovingFirstIntegrationCompactBound D marked K family cut c := by
  apply witnessMovingFirstIntegrationCompact_of_uniformInputs D marked hexistence hparity K family cut
    A s₀ bStar c hc hclass p M b hp hM hb hpressure hexterior hmargin
  exact witnessMovingFastWeightedMass_uniform K hK family s₀ N R hclass.2.1 hN hR
    (fun w => ((hclass.2.2.2 w).1).ge) hchart hbare

end TiltedIsing.Impl.Transfer
