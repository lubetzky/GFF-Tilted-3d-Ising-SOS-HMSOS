-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOccurrenceMatching
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickProjection
import Mathlib.Tactic

public section

open Classical MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.RG

/-- Full routed tests suffice for one field slot in a mixed family, with
the other signed raw children fixed throughout the replacement. -/
theorem sourceRGRawFieldOccurrence_tested_eq_of_routed_tests
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ p ∈ S, ‖p‖ ≤ R) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (p : ℂ), F w (p.re, p.im) ≠ 0 → p ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun w => jetShellInverseDensity 1 (F w)))
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (hs : 0 < s) (hn : 2 ≤ n) (heven : ∀ j, Even (a.words j).length)
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U V : SourceRGRawKernel)
    (φ : JetLowFamily R n)
    (hTest : ∀ (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q)),
      (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ →
      ∀ u : JetWickOutsideSites a i σ,
      let ψ := sourceRGOccurrenceRegionTest hS hSR slices a i φ π σ u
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
    (∑ α : Fin n → JetLeg, ∑' x,
      jetKernelOneStepAlternatingContraction a g (inputs U) α x *
        ∏ j, φ.jetValue j (α j) (x j)) =
    ∑ α : Fin n → JetLeg, ∑' x,
      jetKernelOneStepAlternatingContraction a g (inputs V) α x *
        ∏ j, φ.jetValue j (α j) (x j) := by
  intro g inputs hMass
  letI nonemptySlots : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let P (Y : SourceRGRawKernel) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
      (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
    jetWickMatchingTerm a g (inputs Y) σ v * ∏ j, φ.jetValue (π j)
      (v (Fin.natAdd (q + q) j)).1 (v (Fin.natAdd (q + q) j)).2
  have hzero (Y : SourceRGRawKernel) π σ
      (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid ≠ ⊤)
      (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : P Y π σ v = 0 := by
    simp only [P, jetWickMatchingTerm, ite_eq_right hc, mul_zero, zero_mul]
  have hsplit (Y : SourceRGRawKernel) (hY : Y ∈ ({U, V} : Set SourceRGRawKernel)) π σ
      (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤) :=
    sourceRGRawOccurrenceMatching_split_of_completeMajorant hR hS hSR F hF hz hsupp hG1
      slices a hs heven i mask K Y φ π σ hc C₀ hC₀ hcov (hMass Y hY)
  have hnorm (Y : SourceRGRawKernel) (hY : Y ∈ ({U, V} : Set SourceRGRawKernel)) π σ :
      Summable (fun v => ‖P Y π σ v‖) := by
    by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
    · exact (hsplit Y hY π σ hc).1
    · simp only [hzero Y π σ hc, norm_zero, summable_zero]
  have heq π σ : (∑' v, P U π σ v) = ∑' v, P V π σ v := by
    by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
    · have hU := hsplit U (by simp) π σ hc
      have hV := hsplit V (by simp) π σ hc
      have he := sourceRGRawOccurrenceRegionIntegrand_tsum_eq_of_tested hS hSR slices
        a i mask K U V φ π σ (hTest π σ hc) hU.2.1 hV.2.1
      exact hU.2.2.trans (he.trans hV.2.2.symm)
    · simp only [hzero U π σ hc, hzero V π σ hc, tsum_zero]
  rw [rawAlternatedForm_eq_matching_sum a hn heven g (inputs U) φ (hnorm U (by simp)),
    rawAlternatedForm_eq_matching_sum a hn heven g (inputs V) φ (hnorm V (by simp))]
  change (n.factorial : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin n),
    (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization a * a.wickSign) *
      ∑ σ : Equiv.Perm (Fin q), ∑' v, P U π σ v)) =
    (n.factorial : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin n),
    (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization a * a.wickSign) *
      ∑ σ : Equiv.Perm (Fin q), ∑' v, P V π σ v))
  simp_rw [heq]

end TiltedIsing.Impl.RG

end
