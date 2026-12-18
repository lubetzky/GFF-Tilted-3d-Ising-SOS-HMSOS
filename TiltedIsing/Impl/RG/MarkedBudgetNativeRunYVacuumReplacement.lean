-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOccurrenceMatching
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumForest
import Mathlib.Tactic

public section

open Classical MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.RG

private theorem emptyAlternation_eq_matching_sum
    {s q : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + 0))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel)
    (h : ∀ σ, Summable (fun v => ‖jetWickMatchingTerm a g
      (sourceRGRawMaskedInput a mask K) σ v‖))
    (α : Fin 0 → JetLeg) (x : Fin 0 → ℤ × ℤ) :
    jetKernelOneStepAlternatingContraction a g (sourceRGRawMaskedInput a mask K) α x =
      (jetKernelOneStepDatumNormalization a * a.wickSign) *
        ∑ σ : Equiv.Perm (Fin q), ∑' v,
          jetWickMatchingTerm a g (sourceRGRawMaskedInput a mask K) σ v := by
  unfold jetKernelOneStepAlternatingContraction
  rw [alternating_empty _ rfl]
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  let e : (Fin (q + q) → JetLeg × (ℤ × ℤ)) ≃ (Fin (q + q + 0) → JetLeg × (ℤ × ℤ)) :=
    Equiv.refl _
  have he (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      e z = jetKernelOneStepOccurrences z α x := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun i => i.elim0) t
    simp only [e, Equiv.refl_apply, jetKernelOneStepOccurrences, Fin.append_left]
    rfl
  have ht (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask K)
          (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) =
      a.wickSign * ∑ σ : Equiv.Perm (Fin q),
        jetWickMatchingTerm a g (sourceRGRawMaskedInput a mask K) σ (e z) := by
    simp only [he, jetKernelOneStep_cumulant_eq_wick_graph_sum a heven,
      jetWickMatchingTerm, jetKernelOneStepOccurrences, Fin.append_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  simp_rw [ht, tsum_mul_left]
  have hσ (σ : Equiv.Perm (Fin q)) :
      Summable (fun z => jetWickMatchingTerm a g (sourceRGRawMaskedInput a mask K) σ (e z)) :=
    (h σ).of_norm.comp_injective e.injective
  rw [Summable.tsum_finsetSum (fun σ _ => hσ σ), mul_assoc]
  congr 1

/-- The exact-region test from a Wick occurrence family has adapted
spectral support whenever the external test does. -/
theorem sourceRGOccurrenceRegionTest_support
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (u : JetWickOutsideSites a i σ)
    (hφ : ∀ j α, ∀ᵐ q ∂(φ j α).spectralMeasure, q ∈ S)
    (t : Fin (a.words i).length) (α : Fin 4) :
    ∀ᵐ q ∂(sourceRGOccurrenceRegionTest hS hSR slices a i φ π σ u t α).spectralMeasure,
      q ∈ S :=
  JetWickMarkedLeg.lowOn_support hS hSR slices φ hφ _ α

/-- Replacing one child of a vacuum occurrence family preserves its
complete signed vacuum coefficient when the routed tests agree. -/
theorem sourceRGRawVacuumOccurrence_eq_of_tested
    {s q : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ p ∈ S, ‖p‖ ≤ R) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (p : ℂ), F w (p.re, p.im) ≠ 0 → p ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun w => jetShellInverseDensity 1 (F w)))
    (a : GaussianOccurrenceFamily (Fin s) (q + q + 0))
    (hs : 0 < s) (heven : ∀ j, Even (a.words j).length)
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U V : SourceRGRawKernel)
    (H : ∀ σ : Equiv.Perm (Fin q),
      (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ →
      ∀ u : JetWickOutsideSites a i σ,
      let ψ := sourceRGOccurrenceRegionTest hS hSR slices a i (fun t => t.elim0) 1 σ u
      (∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then U (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t)) =
      ∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then V (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀) :
    let g := jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
    let inputs (Y : SourceRGRawKernel) := sourceRGRawMaskedInput a mask (Function.update K i Y)
    (∀ Y ∈ ({U, V} : Set SourceRGRawKernel), ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant a g (inputs Y) T (fun _ _ => 1))) →
    jetKernelOneStepAlternatingContraction a g (inputs U) Fin.elim0 Fin.elim0 =
      jetKernelOneStepAlternatingContraction a g (inputs V) Fin.elim0 Fin.elim0 := by
  intro g inputs hMass
  letI nonemptySlots : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let φ : JetLowFamily R 0 := fun t => t.elim0
  have hsplit (Y : SourceRGRawKernel) (hY : Y ∈ ({U, V} : Set SourceRGRawKernel)) σ
      (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤) :=
    sourceRGRawOccurrenceMatching_split_of_completeMajorant hR hS hSR F hF hz hsupp hG1
      slices a hs heven i mask K Y φ 1 σ hc C₀ hC₀ hcov (hMass Y hY)
  have hterm (Y : SourceRGRawKernel) (hY : Y ∈ ({U, V} : Set SourceRGRawKernel)) σ :
      Summable (fun v => ‖jetWickMatchingTerm a g (inputs Y) σ v‖) := by
    by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
    · simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using (hsplit Y hY σ hc).1
    · simp only [jetWickMatchingTerm, ite_eq_right hc, mul_zero, norm_zero, summable_zero]
  rw [emptyAlternation_eq_matching_sum a heven g mask _ (hterm U (by simp)),
    emptyAlternation_eq_matching_sum a heven g mask _ (hterm V (by simp))]
  apply congrArg ((jetKernelOneStepDatumNormalization a * a.wickSign) * ·)
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
  · have hU := hsplit U (by simp) σ hc
    have hV := hsplit V (by simp) σ hc
    have he := sourceRGRawOccurrenceRegionIntegrand_tsum_eq_of_tested hS hSR slices
      a i mask K U V φ 1 σ (H σ hc) hU.2.1 hV.2.1
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
      hU.2.2.trans (he.trans hV.2.2.symm)
  · simp only [jetWickMatchingTerm, ite_eq_right hc, mul_zero, tsum_zero]

end TiltedIsing.Impl.RG

end
