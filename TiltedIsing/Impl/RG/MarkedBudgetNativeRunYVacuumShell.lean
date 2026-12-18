-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYVacuumReplacement
import Mathlib.Tactic

public section

open Classical MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.RG

private theorem sourceRGOccurrenceRegionTest_anchor
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ p ∈ S, ‖p‖ ≤ R)
    (slices : JetShellRegionSlices R S f)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i root : Fin s) (hroot : i ≠ root) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤)
    (u : JetWickOutsideSites a i σ) :
    ∃ t : Fin (a.words i).length, ∀ l,
      Summable (fun x => ‖(sourceRGOccurrenceRegionTest hS hSR slices a i φ π σ u).jetValue t l x‖) := by
  let v := jetWickOutsideConfiguration a i u.1
  let z := fun k => jetWickSite a i σ k (u.2 k)
  have hslot (t : Fin (q + q + n)) (ht : a.owner t = i) :
      ∃ j : Fin (a.words i).length, (a.words i).get j = t := by
    subst i
    exact a.exists_word_slot t
  obtain ⟨k, hk | hk⟩ := jetWick_exists_crossing_of_connected a σ i root hroot.symm hc
  · obtain ⟨t, ht⟩ := hslot (jetWickMatchedBlack σ k) hk.1
    refine ⟨t, fun l => JetWickMarkedLeg.lowOn_summable hS hSR slices φ _ ?_ l⟩
    change (match jetWickRouteMarkedLeg a i π σ v z ((a.words i).get t) with
      | .retained j => ∀ l, Summable (fun x => ‖φ.jetValue j l x‖)
      | .crossing .. | .splitWhite .. => True
      | .splitBlack .. => False)
    rw [ht]
    simp only [jetWickMatchedBlack, jetWickRouteMarkedLeg, Fin.addCases_left,
      Equiv.symm_apply_apply, ite_eq_right hk.2]
  · obtain ⟨t, ht⟩ := hslot (jetWickMatchedWhite k) hk.1
    refine ⟨t, fun l => JetWickMarkedLeg.lowOn_summable hS hSR slices φ _ ?_ l⟩
    change (match jetWickRouteMarkedLeg a i π σ v z ((a.words i).get t) with
      | .retained j => ∀ l, Summable (fun x => ‖φ.jetValue j l x‖)
      | .crossing .. | .splitWhite .. => True
      | .splitBlack .. => False)
    rw [ht]
    simp only [jetWickMatchedWhite, jetWickRouteMarkedLeg, Fin.addCases_left,
      Fin.addCases_right, ite_eq_right hk.2]

/-- At the actual shell, a vacuum slot can be replaced using full adapted
tests. When the slot is ordinary, a distinct root provides the summable
crossing occurrence used by ordinary action equality. -/
theorem sourceRGRawVacuumOccurrence_eq_of_adapted_tests
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {s q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (hs : 0 < s) (heven : ∀ t, Even (a.words t).length)
    (i root : Fin s) (mask : (t : Fin s) → (Fin (a.words t).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U V : SourceRGRawKernel)
    (hPair : ∀ ψ : JetLowFamily Real.pi (a.words i).length,
      (∀ t α, ∀ᵐ p ∂(ψ t α).spectralMeasure, p ∈ jetAdaptedLowRegion D j) →
      (i ≠ root → ∃ t, ∀ l, Summable (fun x => ‖ψ.jetValue t l x‖)) →
      (∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then U (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t)) =
      ∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then V (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t)) :
    let g := sourceRGPairing D shells j
    let inputs (Y : SourceRGRawKernel) := sourceRGRawMaskedInput a mask (Function.update K i Y)
    (∀ Y ∈ ({U, V} : Set SourceRGRawKernel), ∀ C : ℝ, 0 ≤ C →
      Summable (jetKernelOneStepCompleteMajorant a g.value (inputs Y) C (fun _ _ => 1))) →
    jetKernelOneStepAlternatingContraction a g.value (inputs U)
        (fun t => (Fin.cast hn t).elim0) (fun t => (Fin.cast hn t).elim0) =
      jetKernelOneStepAlternatingContraction a g.value (inputs V)
        (fun t => (Fin.cast hn t).elim0) (fun t => (Fin.cast hn t).elim0) := by
  subst n
  intro g inputs hMass
  obtain ⟨⟨hsupp, ⟨G⟩⟩, hsm⟩ := H
  let F := shells j
  let X := jetAdaptedLowRegion D j
  let f := fun w => jetShellInverseDensity 1 (F w)
  letI normedGroup := G.normedGroup
  letI innerSpace := G.innerSpace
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
  have hspec (w : Fin 2) (q : ℂ) (hq : f w q ≠ 0) : q ∈ X :=
    hSupp w q (by intro h; exact hq (by simp [f, jetShellInverseDensity, h]))
  have hXπ (q : ℂ) (hq : q ∈ X) : ‖q‖ ≤ Real.pi := (hXR q hq).trans hπ.le
  let slices := JetShellRegionSlices.of_multiplier hX hXπ
    (fun w => (hf w).continuousOn.integrableOn_compact hX) hspec hsumm
  let amplitude (l : JetLeg) := Real.sqrt (cΓ * infraredScale D.shell j) * (infraredScale D.shell j) ^ l.2.order
  let B : ℝ := (∑ l, amplitude l) ^ 2
  have hA (l : JetLeg) : 0 ≤ amplitude l := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  have hA' (l : JetLeg) : amplitude l ≤ ∑ m, amplitude m :=
    Finset.single_le_sum (fun m _ => hA m) (Finset.mem_univ l)
  have hcov (l m : JetLeg × (ℤ × ℤ)) : ‖jetKernelOneStepShellPairing (jetShellMultiplierJets f) l m‖ ≤ B := by
    change ‖(sourceRGShellPairing D (shells j)).value l m‖ ≤ B
    rw [G.gram]
    refine (norm_inner_le_norm (G.left l) (G.right m)).trans ?_
    change _ ≤ (∑ l, amplitude l) ^ 2
    rw [pow_two]
    exact mul_le_mul ((G.left_bound l).trans (hA' l.1)) ((G.right_bound m).trans (hA' m.1))
      (norm_nonneg _) (Finset.sum_nonneg (fun l _ => hA l))
  let φ : JetLowFamily Real.pi 0 := fun t => t.elim0
  apply sourceRGRawVacuumOccurrence_eq_of_tested le_rfl hX hXπ F hF
    (fun w => jetWick_chart_boundary_zero_of_support hπ (F w) (fun q h => hXR q (hSupp w q h)))
    hSupp (fun m w => hsumm _ m w) slices a hs heven i mask K U V ?_ B (sq_nonneg _) hcov hMass
  intro σ hc u
  exact hPair _
    (sourceRGOccurrenceRegionTest_support hX hXπ slices a i φ 1 σ u (fun t => t.elim0))
    (fun hroot => sourceRGOccurrenceRegionTest_anchor hX hXπ slices a i root hroot φ 1 σ hc u)

end TiltedIsing.Impl.RG

end
