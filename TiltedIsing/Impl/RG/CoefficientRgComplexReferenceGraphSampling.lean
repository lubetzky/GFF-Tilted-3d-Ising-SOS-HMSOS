-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceSampling
public import TiltedIsing.Impl.RG.CriticalFlowReferenceConnectedSampling
import all TiltedIsing.Impl.RG.CriticalFlowReferenceConnectedSampling
import all TiltedIsing.Impl.RG.CriticalFlowReferenceGraphSampling
import Mathlib.Tactic

/-! # Signed Poisson replacement for connected complex reference graphs -/

public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.RG

/-- Orient an actual complex Wick line from its black endpoint to its
white endpoint, keeping the endpoint momentum jets (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
@[expose] noncomputable def coefficientRgComplexReferenceWickGraphLine
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℂ) {n : ℕ} (tail head : Option (Fin n)) (k : ℕ)
    (w : Fin 2) (black white : JetMultiIndex) (hz : ‖z k‖ < 1) :
    ReferenceSamplingGraphLine (D.cutoffConvention hdet) n :=
  let f := coefficientRgComplexReferenceSamplingFactor D hdet z w k hz
  let q := fun p : ReferenceSamplingPlane => referencePairCoordinates ((2 * Real.pi) • p)
  let J := fun p => jetLegMultiplier (jetBlackLabel w) black (q p) *
    jetLegMultiplier (jetWhiteLabel w) white (q p)
  let hq : ContDiff ℝ ∞ q := referencePairCoordinates.toContinuousLinearMap.contDiff.comp
    (by fun_prop)
  ⟨tail, head, (f.withMultiplier J
    (((jetLegMultiplier_contDiff (jetBlackLabel w) black).comp hq).mul
      ((jetLegMultiplier_contDiff (jetWhiteLabel w) white).comp hq))).reverseMomentum⟩

/-- The continuum line at lattice endpoints equals the exact complex Wick
pairing used by the reference history, with both endpoint jets (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceWickGraphLine_amplitude_lattice
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℂ) {n : ℕ} (tail head : Option (Fin n)) (k : ℕ)
    (w : Fin 2) (black white : JetMultiIndex) (hz : ‖z k‖ < 1) (x : Fin n → Fin 2 → ℤ) :
    let g := criticalComplexShells D z true k
    let atSite : Option (Fin n) → ℤ × ℤ := fun i => i.elim 0 (fun j => (x j 0, x j 1))
    (coefficientRgComplexReferenceWickGraphLine D hdet z tail head k w black white hz).amplitude
      (fun i => referenceLatticePoint (x i)) =
      jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g v)) black white w
        (atSite tail - atSite head) := by
  intro g atSite
  have hpos (i : Option (Fin n)) :
      referenceSamplingGraphPosition (fun j => referenceLatticePoint (x j)) i =
        referenceLatticePoint ![(atSite i).1, (atSite i).2] := by
    cases i with
    | none =>
      apply WithLp.ofLp_injective
      funext a
      fin_cases a <;> simp [referenceSamplingGraphPosition, referenceLatticePoint, atSite]
    | some i =>
      apply WithLp.ofLp_injective
      funext a
      fin_cases a <;> rfl
  have hdif : referenceSamplingGraphPosition (fun i => referenceLatticePoint (x i)) tail -
      referenceSamplingGraphPosition (fun i => referenceLatticePoint (x i)) head =
        referenceLatticePoint ![(atSite tail - atSite head).1, (atSite tail - atSite head).2] := by
    rw [hpos, hpos]
    apply WithLp.ofLp_injective
    funext a
    fin_cases a <;> simp [referenceLatticePoint]
  unfold ReferenceSamplingGraphLine.amplitude
  dsimp only [coefficientRgComplexReferenceWickGraphLine]
  rw [ReferenceCutoffFactor.reverseMomentum_fourier, hdif,
    jetShellMultiplierJets_eq_reference_fourierInv, SchwartzMap.fourierInv_coe]
  apply congrArg (fun F : ReferenceSamplingPlane → ℂ => 𝓕⁻ F
    (referenceLatticePoint ![(atSite tail - atSite head).1, (atSite tail - atSite head).2]))
  funext p
  rw [ReferenceCutoffFactor.withMultiplier_spectrum, coefficientRgComplexReferenceSamplingFactor_spectrum]

/-- On a connected complex reference Wick graph, Poisson replacement
preserves the signed coefficient and any finite external Taylor jet.
The bound on the number of lines at each vertex is independent of
the graph order (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceWickGraph_tsum_eq_continuum_of_connected
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℂ) {n : ℕ} {E : Type*} [Fintype E]
    (tail head : E → Option (Fin (n + 1))) (shell : E → ℕ) (w : E → Fin 2)
    (black white : E → JetMultiIndex) (hz : ∀ e, ‖z (shell e)‖ < 1)
    (a : ℂ) (jets : Fin (n + 1) → List ReferenceSamplingPlane)
    (hsmall : 8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ <
      2 * Real.pi) :
    let line e := coefficientRgComplexReferenceWickGraphLine D hdet z (tail e) (head e)
      (shell e) (w e) (black e) (white e) (hz e)
    let F x := (a * ∏ e, (line e).amplitude x) * ∏ i, referenceVertexJetWeight (jets i) (x i)
    ReferenceSamplingGraphLine.RootedConnected line →
    (∀ i : Fin (n + 1), ∃ S : Finset E, (∀ e, e ∈ S ↔ (line e).Incident i) ∧ S.card ≤ 4) →
    (∑' x : Fin (n + 1) → Fin 2 → ℤ,
      let g := criticalComplexShells D z true
      let atSite : Option (Fin (n + 1)) → ℤ × ℤ := fun i => i.elim 0 (fun j => (x j 0, x j 1))
      (a * ∏ e, jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g (shell e) v))
        (black e) (white e) (w e) (atSite (tail e) - atSite (head e))) *
        ∏ i, referenceVertexJetWeight (jets i) (referenceLatticePoint (x i))) = ∫ x, F x := by
  classical
  intro line F hc hdeg
  let W (x : Fin (n + 1) → ReferenceSamplingPlane) :=
    a * ∏ i, referenceVertexJetWeight (jets i) (x i)
  let B := ‖a‖ * ∏ i, referenceVertexJetBound (jets i)
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg
    (fun i _ => referenceVertexJetBound_nonneg (jets i)))
  have hW : Measurable W := (continuous_const.mul (continuous_finsetProd _ (fun i _ =>
    (referenceVertexJetWeight_continuous (jets i)).comp (continuous_apply i)))).measurable
  have hpoly (x : Fin (n + 1) → ReferenceSamplingPlane) :
      ‖W x‖ ≤ B * ∏ i, (1 + ‖x i‖) ^ (jets i).length := by
    simp only [W, B, norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => referenceVertexJetWeight_norm_le (jets i) (x i))) (norm_nonneg _)
  have hlat : Integrable F (Measure.pi (fun _ => referenceSamplingCounting)) := by
    have h := referenceSampling_graph_integrable_mixed_of_connected line hc W hW
      (fun i => (jets i).length) B hB hpoly Finset.univ
    simp only [Finset.mem_univ, ite_true] at h
    convert h using 1
    funext x
    dsimp only [F, W]
    ac_rfl
  have hgraph := referenceSampling_connectedGraphTaylor_eq_integral (D.cutoffConvention hdet)
    line a jets hsmall hc hdeg
  change (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) = ∫ x, F x at hgraph
  rw [reference_integral_pi_samplingCounting F hlat] at hgraph
  refine Eq.trans (tsum_congr fun x => ?_) hgraph
  dsimp only [F]
  congr 2
  apply Finset.prod_congr rfl
  intro e _
  exact (coefficientRgComplexReferenceWickGraphLine_amplitude_lattice D hdet z
    (tail e) (head e) (shell e) (w e) (black e) (white e) (hz e) x).symm

end TiltedIsing.Impl.RG
