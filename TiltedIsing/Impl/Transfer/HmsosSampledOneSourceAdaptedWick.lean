-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickProjection
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalDatum
import TiltedIsing.Impl.RG.JetKernelOneStepRunningSlices
import Mathlib.Tactic

/-! # Signed replacement on the actual sampled source shell -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff

/-- Full pairings at the incoming adapted region suffice to replace
the marked raw child in a signed datum of the actual sampled shell.
An outgoing test at the next region embeds into the incoming region.
The shell supplies the low spectral decomposition and the uniform
bound on its Wick lines (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_tested_eq_of_adaptedFullPairings
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {s : ℕ} (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (K : Fin s → JetKernel D.shell.p) (U W : SourceRGRawKernel)
    (hPair : ∀ ψ : JetLowFamily Real.pi (d.degree i + 2),
      (∀ l α, ∀ᵐ q ∂(ψ l α).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U (d.degree i + 2) α x * ∏ l, ψ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W (d.degree i + 2) α x * ∏ l, ψ.jetValue l (α l) (x l))
    {R : ℝ} (hR : R ≤ Real.pi) (φ : JetLowFamily R d.external)
    (hφ : ∀ l α, ∀ᵐ q ∂(φ l α).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
    let g := sourceRGPairing D shells j
    let inputs (Y : SourceRGRawKernel) := Function.update (fun l => (K l).value) i Y
    (∀ Y ∈ ({U, W} : Set SourceRGRawKernel), ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (inputs Y)) T (fun _ _ => 1))) →
    (∑ α : Fin d.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g s d (inputs U) d.external α x *
        ∏ l, φ.jetValue l (α l) (x l)) =
      ∑ α : Fin d.external → JetLeg, ∑' x,
        sourceRGRawColorContraction g s d (inputs W) d.external α x *
          ∏ l, φ.jetValue l (α l) (x l) := by
  intro g inputs hMass
  obtain ⟨⟨hsupp, ⟨G⟩⟩, hsm⟩ := H
  let F := shells j
  let X := jetAdaptedLowRegion D j
  let f := fun w => jetShellInverseDensity 1 (F w)
  let _ := G.normedGroup
  let _ := G.innerSpace
  have hπ : jetEnlargedSamplingRadius D j < Real.pi := by
    have h := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).2
    linarith [Real.pi_pos]
  have hX : IsCompact X := isCompact_jetAdaptedLowRegion D j
  have hXR (q : ℂ) (hq : q ∈ X) : ‖q‖ ≤ jetEnlargedSamplingRadius D j := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      jetAdaptedLowRegion_subset_enlargedBall D j hq
  have hSupp (w : Fin 2) (q : ℂ) (hq : F w (q.re, q.im) ≠ 0) : q ∈ X :=
    (hsupp w hq).2
  have hF (w : Fin 2) : ContDiff ℝ ∞ (F w) := contDiff_infty.mpr (hsm w)
  have hshell : JetCanonicalShellBounds G.gramSpace g κ (infraredScale D.shell j) c₁ cΓ :=
    ⟨G.left, G.right, G.gram, G.left_bound, G.right_bound, G.line_summable, G.line_bound⟩
  have hsumm := jetShellMultiplierJets_summable_of_shellBounds f G.gramSpace G.kappa_nonneg hshell
  have hf (w : Fin 2) : Continuous (f w) := by
    unfold f jetShellInverseDensity
    exact continuous_const.mul ((hF w).continuous.comp (by fun_prop))
  have hs (w : Fin 2) (q : ℂ) (hq : f w q ≠ 0) : q ∈ X :=
    hSupp w q (by intro h; exact hq (by simp [f, jetShellInverseDensity, h]))
  have hXπ (q : ℂ) (hq : q ∈ X) : ‖q‖ ≤ Real.pi := (hXR q hq).trans hπ.le
  let slices := JetShellRegionSlices.of_multiplier hX hXπ
    (fun w => (hf w).continuousOn.integrableOn_compact hX) hs hsumm
  let A (l : JetLeg) := Real.sqrt (cΓ * infraredScale D.shell j) * (infraredScale D.shell j) ^ l.2.order
  let B : ℝ := (∑ l, A l) ^ 2
  have hA (l : JetLeg) : 0 ≤ A l := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  have hA' (l : JetLeg) : A l ≤ ∑ m, A m :=
    Finset.single_le_sum (fun m _ => hA m) (Finset.mem_univ l)
  have hcov (l m : JetLeg × (ℤ × ℤ)) : ‖g.value l m‖ ≤ B := by
    change ‖(sourceRGShellPairing D (shells j)).value l m‖ ≤ B
    rw [G.gram]
    refine (norm_inner_le_norm (G.left l) (G.right m)).trans ?_
    change _ ≤ (∑ l, A l) ^ 2
    rw [pow_two]
    exact mul_le_mul ((G.left_bound l).trans (hA' l.1)) ((G.right_bound m).trans (hA' m.1))
      (norm_nonneg _) (Finset.sum_nonneg (fun l _ => hA l))
  let ψ : JetLowFamily Real.pi d.external := fun l a => (φ l a).weaken hR
  have hψ (l : Fin d.external) (a : Fin 4) : ∀ᵐ q ∂(ψ l a).spectralMeasure, q ∈ X :=
    (hφ l a).mono (fun q hq => jetAdaptedLowRegion_antitone D (Nat.le_succ j) hq)
  have hv (l : Fin d.external) (a : JetLeg) (x : ℤ × ℤ) : ψ.jetValue l a x = φ.jetValue l a x :=
    (φ l a.1).weaken_jet_value hR a.2 _
  have he := sourceRGRawColorContraction_tested_eq_of_fullPairings le_rfl hX hXπ F hF
    (fun w => jetWick_chart_boundary_zero_of_support hπ (F w) (fun q h => hXR q (hSupp w q h)))
    hSupp (fun m w => hsumm _ m w) slices d i K U W ψ hψ hPair B (sq_nonneg _) hcov hMass
  simp only [hv] at he
  exact he

end TiltedIsing.Impl.RG
