-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityRawWickSplit
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceAdaptedWick
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickProjection
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalDatum
import TiltedIsing.Impl.RG.JetKernelOneStepRunningSlices
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false in
/-- Split the signed matching in absolute marked coordinates. The
unweighted complete majorant pays both the original matching and the
summation over the split-loop sites. -/
private theorem rawAssignedMatching_split_of_completeMajorant
    {s : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v)))
    (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (A : Fin s → SourceRGRawKernel) (Y : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀)
    (hMass : ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant d.family
        (jetKernelOneStepShellPairing (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
        (sourceRGRawMaskedInput d.family d.mask (Function.update A i Y))
        T (fun _ _ => 1))) :
    let f := fun w => jetShellInverseDensity 1 (F w)
    let g := jetKernelOneStepShellPairing (jetShellMultiplierJets f)
    let input := sourceRGRawMaskedInput d.family d.mask (Function.update A i Y)
    let V := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    let Z := jetWickSiteIndex d.family i σ
    let L (v : V) := jetWickMatchingTerm d.family g input σ v *
      ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
        (v (Fin.natAdd (d.pairs + d.pairs) j)).2
    let Fsplit (v : V × ((k : Fin d.pairs) → Z k)) :=
      sourceRGRawAssignedRegionIntegrand hS hSR slices d i A Y φ π σ v.1 v.2
    Summable (fun v => ‖L v‖) ∧ Summable (fun v => ‖Fsplit v‖) ∧ (∑' v, L v) = ∑' v, Fsplit v := by
  intro f g U V Z T₀ Fsplit
  let a : GaussianOccurrenceFamily (Fin s) (d.pairs + d.pairs + d.external) := d.family
  let L (v : V) (k : Fin d.pairs) := jetWickRegionSiteRow hS hSR slices φ a i π σ v k
  let G (v : V) : Matrix (Fin d.pairs) (Fin d.pairs) ℂ :=
    jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))
  let X (v : V) := ∏ j : Fin d.external, φ.jetValue (π j)
    (v (Fin.natAdd (d.pairs + d.pairs) j)).1 (v (Fin.natAdd (d.pairs + d.pairs) j)).2
  let M (v : V) := jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v
  let _ : Nonempty (Fin s) := ⟨⟨0, d.arity_pos⟩⟩
  obtain ⟨B, hB, hbound⟩ := jetWickRegionSiteRow_split_mass_le f hS hSR slices hG1
  let T := 1 + B + C₀
  have hT : 0 < T := by positivity
  have hBT : B ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hCT : C₀ ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hGG (v : V) (b w : Fin d.pairs) : ‖G v b w‖ ≤ T ^ 2 :=
    (hcov _ _).trans hCT
  have hrow (v : V) (k : Fin d.pairs) :=
    jetWickRegionSiteRow_hasSum hR hS hSR F hF hz hsupp hG1 slices φ a i π σ v k
  have hL₁ (v : V) (k : Fin d.pairs) : Summable (fun z => ‖L v k z‖) := (hrow v k).1
  have hL₂ (v : V) (k : Fin d.pairs) : HasSum (L v k) (G v (σ k) k) := (hrow v k).2.1
  have hL₃ (v : V) (k : Fin d.pairs) (he : a.blackVertex (σ k) = a.whiteVertex k) :
      (∑' z, ‖L v k z‖) ≤ T ^ 2 := by
    by_cases hh : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
    · exact (hbound φ a i π σ v k hh.1 hh.2).trans hBT
    · rw [(hrow v k).2.2 hh]
      exact hGG v (σ k) k
  have hL₄ (v : V) (k : Fin d.pairs) (hne : a.blackVertex (σ k) ≠ a.whiteVertex k) :
      (∑' z, ‖L v k z‖) = ‖G v (σ k) k‖ :=
    (hrow v k).2.2 (fun h => hne (h.1.trans h.2.symm))
  have heven (j : Fin s) : Even (a.words j).length := (d.length j).symm ▸ d.even j
  have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
  have hM : Summable (fun v => ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T) := by
    let mass (j : Fin d.external) (l : JetLeg) :=
      ∫ q, ‖((φ (π j) l.1).jet l.2).density q‖ ∂((φ (π j) l.1).jet l.2).spectralMeasure
    let b (j : Fin d.external) := ∑ l : JetLeg, mass j l
    have hmass (j : Fin d.external) (l : JetLeg) : 0 ≤ mass j l :=
      MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
    have hX (v : V) : ‖X v‖ ≤ ∏ j, b j := by
      unfold X
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      exact (JetLowFunction.norm_value_le _ _).trans
        (Finset.single_le_sum (fun l _ => hmass j l) (Finset.mem_univ _))
    apply ((hMass T hT.le).mul_left (∏ j, b j)).of_nonneg_of_le
    · intro v
      unfold jetKernelOneStepWickMajorant
      positivity
    · intro v
      have hW : 0 ≤ jetKernelOneStepWickMajorant a (G v) T := by
        unfold jetKernelOneStepWickMajorant
        positivity
      have ht := mul_le_mul_of_nonneg_right (hX v) (mul_nonneg (norm_nonneg (jetKernelOneStepInputProduct a U v)) hW)
      change ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T ≤
        (∏ j, b j) * (1 * ‖jetKernelOneStepInputProduct a U v‖ * jetKernelOneStepWickMajorant a (G v) T)
      simp only [M, norm_mul, hsign, mul_one, one_mul]
      exact (le_of_eq (by ring)).trans (ht.trans_eq (by ring))
  have hs := jetWick_split_sites_joint_summable a heven σ hconn Z G M T hT hGG L
    hL₁ hL₃ hL₄ hM
  have he := jetWick_split_matching_tsum a heven σ hconn Z G M T hT hGG L
    hL₁ hL₂ hL₃ hL₄ hM
  have hbefore (v : V) :
      jetWickMatchingTerm a g U σ v * X v = M v * ∏ k, G v (σ k) k := by
    have hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ := hconn
    erw [jetWickMatchingTerm, ite_eq_left hc]
    change jetKernelOneStepInputProduct a U v *
      ((Equiv.Perm.sign σ : ℂ) * ∏ k, G v (σ k) k) * X v =
      (jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v) *
        ∏ k, G v (σ k) k
    ring
  have hafter (v : V × ((k : Fin d.pairs) → Z k)) :
      M v.1 * (∏ k, L v.1 k (v.2 k)) = sourceRGRawAssignedRegionIntegrand hS hSR slices d i A Y φ π σ v.1 v.2 := by
    change (jetKernelOneStepInputProduct a U v.1 * (Equiv.Perm.sign σ : ℂ) * X v.1) *
      (∏ k, L v.1 k (v.2 k)) =
      jetKernelOneStepInputProduct a U v.1 *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k, L v.1 k (v.2 k)) * X v.1
    ring
  have hnorm : Summable (fun v : V × ((k : Fin d.pairs) → Z k) =>
      ‖sourceRGRawAssignedRegionIntegrand hS hSR slices d i A Y φ π σ v.1 v.2‖) :=
    hs.congr (fun v => congrArg norm (hafter v))
  refine ⟨?_, hnorm, ?_⟩
  · refine hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    change ‖jetWickMatchingTerm a g U σ v * X v‖ ≤ _
    rw [hbefore, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_prod]
    have hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ := hconn
    have h := jetKernelOneStep_wickPermutation_le_majorant (q := d.pairs) (n := d.external)
      a heven (G v) T hT (hGG v) σ
    simpa only [ite_eq_left hc, gaussianMomentCoefficient, norm_mul, norm_prod,
      hsign, one_mul] using h
  change (∑' v : V, jetWickMatchingTerm a g U σ v * X v) = _
  calc
    _ = ∑' v : V, M v * ∏ k, G v (σ k) k := tsum_congr hbefore
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), M v.1 * ∏ k, L v.1 k (v.2 k) := he
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), sourceRGRawAssignedRegionIntegrand hS hSR slices d i A Y φ π σ v.1 v.2 :=
      tsum_congr hafter

private theorem sourceRGRawColorContraction_tested_eq_of_ordinaryAction_region
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (hAct : (sourceRGActionSetoid D j).r K L) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    {s : ℕ} {R : ℝ} (hR : R ≤ Real.pi)
    (hS : IsCompact (jetAdaptedLowRegion D j)) (hSR : ∀ q ∈ jetAdaptedLowRegion D j, ‖q‖ ≤ R) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ jetAdaptedLowRegion D j)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R (jetAdaptedLowRegion D j) (fun w => jetShellInverseDensity 1 (F w)))
    (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (A : Fin s → SourceRGRawKernel) (root : Fin s) (hroot : root ≠ i)
    (φ : JetLowFamily R d.external) (hφ : ∀ l α, ∀ᵐ q ∂(φ l α).spectralMeasure, q ∈ jetAdaptedLowRegion D j)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀) :
    let g := jetKernelOneStepShellPairingData D.shell.p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
    let inputs (Y : SourceRGRawKernel) := Function.update A i Y
    (∀ Y ∈ ({K.value, L.value} : Set SourceRGRawKernel), ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (inputs Y)) T (fun _ _ => 1))) →
    (∑ α : Fin d.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g s d (inputs K.value) d.external α x *
        ∏ j, φ.jetValue j (α j) (x j)) =
      ∑ α : Fin d.external → JetLeg, ∑' x,
        sourceRGRawColorContraction g s d (inputs L.value) d.external α x *
          ∏ j, φ.jetValue j (α j) (x j) := by
  intro g inputs hMass
  let a := d.family
  let M (Y : SourceRGRawKernel) := sourceRGRawMaskedInput a d.mask (inputs Y)
  let P (Y : SourceRGRawKernel) (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
      (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    jetWickMatchingTerm a g.value (M Y) σ v * ∏ j, φ.jetValue (π j)
      (v (Fin.natAdd (d.pairs + d.pairs) j)).1 (v (Fin.natAdd (d.pairs + d.pairs) j)).2
  let _ : Nonempty (Fin s) := ⟨⟨0, d.arity_pos⟩⟩
  have heven (l : Fin s) : Even (a.words l).length := (d.length l).symm ▸ d.even l
  have hzero (Y : SourceRGRawKernel) π σ
      (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid ≠ ⊤)
      (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) : P Y π σ v = 0 := by
    simp only [P, jetWickMatchingTerm, ite_eq_right hc, mul_zero, zero_mul]
  have hsplit (Y : SourceRGRawKernel) (hY : Y ∈ ({K.value, L.value} : Set SourceRGRawKernel)) π σ
      (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤) :=
    rawAssignedMatching_split_of_completeMajorant hR hS hSR F hF hz hsupp hG1 slices d i A Y φ π σ
      hc C₀ hC₀ hcov (hMass Y hY)
  have hs (Y : SourceRGRawKernel) (hY : Y ∈ ({K.value, L.value} : Set SourceRGRawKernel)) π σ :
      Summable (fun v => ‖P Y π σ v‖) := by
    by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
    · exact (hsplit Y hY π σ hc).1
    · simp only [hzero Y π σ hc, norm_zero, summable_zero]
  have heq π σ : (∑' v, P K.value π σ v) = ∑' v, P L.value π σ v := by
    by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
    · have hu := hsplit K.value (by simp) π σ hc
      have hw := hsplit L.value (by simp) π σ hc
      exact hu.2.2.trans ((sourceRGRawAssignedRegionIntegrand_tsum_eq_of_ordinaryAction D j hAct hκ hρ hK hL hS hSR
        slices d i A φ root hroot hφ π σ hc hu.2.1 hw.2.1).trans hw.2.2.symm)
    · simp only [hzero K.value π σ hc, hzero L.value π σ hc, tsum_zero]
  have hcoeff (Y : SourceRGRawKernel) (α : Fin d.external → JetLeg)
      (x : Fin d.external → ℤ × ℤ) :
      sourceRGRawColorContraction g s d (inputs Y) d.external α x =
        jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value (M Y) α x := by
    change sourceRGRawSector
      (jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value (M Y))
      d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
  simp_rw [hcoeff]
  rw [rawAlternatedForm_eq_matching_sum (q := d.pairs) (n := d.external)
      a d.nonconstant heven g.value (M K.value) φ (hs K.value (by simp)),
    rawAlternatedForm_eq_matching_sum (q := d.pairs) (n := d.external)
      a d.nonconstant heven g.value (M L.value) φ (hs L.value (by simp))]
  change (d.external.factorial : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin d.external),
    (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization a * a.wickSign) *
      ∑ σ : Equiv.Perm (Fin d.pairs), ∑' v, P K.value π σ v)) =
    (d.external.factorial : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin d.external),
    (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization a * a.wickSign) *
      ∑ σ : Equiv.Perm (Fin d.pairs), ∑' v, P L.value π σ v))
  simp_rw [heq]

/-- On the actual sampled shell, two ordinary representatives with equal
adapted action give the same signed datum on outgoing tests. The other raw
slots, including the marked child, are held fixed. -/
theorem sourceRGRawColorContraction_tested_eq_of_ordinaryAction
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {s : ℕ} (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (A : Fin s → SourceRGRawKernel) (root : Fin s) (hroot : root ≠ i)
    {K L : JetKernel D.shell.p} (hAct : (sourceRGActionSetoid D j).r K L)
    (hρ : 0 < ρ) (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    {R : ℝ} (hR : R ≤ Real.pi) (φ : JetLowFamily R d.external)
    (hφ : ∀ l α, ∀ᵐ q ∂(φ l α).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
    let g := sourceRGPairing D shells j
    let inputs (Y : SourceRGRawKernel) := Function.update A i Y
    (∀ Y ∈ ({K.value, L.value} : Set SourceRGRawKernel), ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (inputs Y)) T (fun _ _ => 1))) →
    (∑ α : Fin d.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g s d (inputs K.value) d.external α x *
        ∏ l, φ.jetValue l (α l) (x l)) =
      ∑ α : Fin d.external → JetLeg, ∑' x,
        sourceRGRawColorContraction g s d (inputs L.value) d.external α x *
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
  let amplitude (l : JetLeg) := Real.sqrt (cΓ * infraredScale D.shell j) * (infraredScale D.shell j) ^ l.2.order
  let B : ℝ := (∑ l, amplitude l) ^ 2
  have hA (l : JetLeg) : 0 ≤ amplitude l := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  have hA' (l : JetLeg) : amplitude l ≤ ∑ m, amplitude m :=
    Finset.single_le_sum (fun m _ => hA m) (Finset.mem_univ l)
  have hcov (l m : JetLeg × (ℤ × ℤ)) : ‖g.value l m‖ ≤ B := by
    change ‖(sourceRGShellPairing D (shells j)).value l m‖ ≤ B
    rw [G.gram]
    refine (norm_inner_le_norm (G.left l) (G.right m)).trans ?_
    change _ ≤ (∑ l, amplitude l) ^ 2
    rw [pow_two]
    exact mul_le_mul ((G.left_bound l).trans (hA' l.1)) ((G.right_bound m).trans (hA' m.1))
      (norm_nonneg _) (Finset.sum_nonneg (fun l _ => hA l))
  let ψ : JetLowFamily Real.pi d.external := fun l a => (φ l a).weaken hR
  have hψ (l : Fin d.external) (a : Fin 4) : ∀ᵐ q ∂(ψ l a).spectralMeasure, q ∈ X :=
    (hφ l a).mono (fun q hq => jetAdaptedLowRegion_antitone D (Nat.le_succ j) hq)
  have hv (l : Fin d.external) (a : JetLeg) (x : ℤ × ℤ) : ψ.jetValue l a x = φ.jetValue l a x :=
    (φ l a.1).weaken_jet_value hR a.2 _
  have he := sourceRGRawColorContraction_tested_eq_of_ordinaryAction_region D j hAct
    G.kappa_nonneg hρ hK hL le_rfl hX hXπ F hF
    (fun w => jetWick_chart_boundary_zero_of_support hπ (F w) (fun q h => hXR q (hSupp w q h)))
    hSupp (fun m w => hsumm _ m w) slices d i A root hroot ψ hψ B (sq_nonneg _) hcov hMass
  simp only [hv] at he
  exact he

end TiltedIsing.Impl.RG
