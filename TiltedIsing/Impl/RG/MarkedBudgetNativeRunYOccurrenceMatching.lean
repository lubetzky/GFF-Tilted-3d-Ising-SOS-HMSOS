-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOccurrenceReplacement
import Mathlib.Tactic

public section

open Classical MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.RG

/-- Split the signed matching in absolute marked coordinates. The
unweighted complete majorant pays both the original matching and the
summation over the split-loop sites. -/
theorem sourceRGRawOccurrenceMatching_split_of_completeMajorant
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v)))
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (hs : 0 < s) (heven : ∀ j, Even (a.words j).length)
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop) (A : Fin s → SourceRGRawKernel) (Y : SourceRGRawKernel)
    (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀)
    (hMass : ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant a
        (jetKernelOneStepShellPairing (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
        (sourceRGRawMaskedInput a mask (Function.update A i Y))
        T (fun _ _ => 1))) :
    let f := fun w => jetShellInverseDensity 1 (F w)
    let g := jetKernelOneStepShellPairing (jetShellMultiplierJets f)
    let input := sourceRGRawMaskedInput a mask (Function.update A i Y)
    let V := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let Z := jetWickSiteIndex a i σ
    let L (v : V) := jetWickMatchingTerm a g input σ v *
      ∏ j : Fin n, φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
        (v (Fin.natAdd (q + q) j)).2
    let Fsplit (v : V × ((k : Fin q) → Z k)) :=
      sourceRGRawOccurrenceRegionIntegrand hS hSR slices a i mask A Y φ π σ v.1 v.2
    Summable (fun v => ‖L v‖) ∧ Summable (fun v => ‖Fsplit v‖) ∧ (∑' v, L v) = ∑' v, Fsplit v := by
  intro f g U V Z T₀ Fsplit
  let L (v : V) (k : Fin q) := jetWickRegionSiteRow hS hSR slices φ a i π σ v k
  let G (v : V) : Matrix (Fin q) (Fin q) ℂ :=
    jetKernelOneStepCovariance g (fun j => v (Fin.castAdd n j))
  let X (v : V) := ∏ j : Fin n, φ.jetValue (π j)
    (v (Fin.natAdd (q + q) j)).1 (v (Fin.natAdd (q + q) j)).2
  let M (v : V) := jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v
  letI nonemptySlots : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨B, hB, hbound⟩ := jetWickRegionSiteRow_split_mass_le f hS hSR slices hG1
  let T := 1 + B + C₀
  have hT : 0 < T := by positivity
  have hBT : B ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hCT : C₀ ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hGG (v : V) (b w : Fin q) : ‖G v b w‖ ≤ T ^ 2 :=
    (hcov _ _).trans hCT
  have hrow (v : V) (k : Fin q) :=
    jetWickRegionSiteRow_hasSum hR hS hSR F hF hz hsupp hG1 slices φ a i π σ v k
  have hL₁ (v : V) (k : Fin q) : Summable (fun z => ‖L v k z‖) := (hrow v k).1
  have hL₂ (v : V) (k : Fin q) : HasSum (L v k) (G v (σ k) k) := (hrow v k).2.1
  have hL₃ (v : V) (k : Fin q) (he : a.blackVertex (σ k) = a.whiteVertex k) :
      (∑' z, ‖L v k z‖) ≤ T ^ 2 := by
    by_cases hh : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
    · exact (hbound φ a i π σ v k hh.1 hh.2).trans hBT
    · rw [(hrow v k).2.2 hh]
      exact hGG v (σ k) k
  have hL₄ (v : V) (k : Fin q) (hne : a.blackVertex (σ k) ≠ a.whiteVertex k) :
      (∑' z, ‖L v k z‖) = ‖G v (σ k) k‖ :=
    (hrow v k).2.2 (fun h => hne (h.1.trans h.2.symm))
  have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
  have hM : Summable (fun v => ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T) := by
    let mass (j : Fin n) (l : JetLeg) :=
      ∫ q, ‖((φ (π j) l.1).jet l.2).density q‖ ∂((φ (π j) l.1).jet l.2).spectralMeasure
    let b (j : Fin n) := ∑ l : JetLeg, mass j l
    have hmass (j : Fin n) (l : JetLeg) : 0 ≤ mass j l :=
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
  have hsplit := jetWick_split_sites_joint_summable a heven σ hconn Z G M T hT hGG L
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
  have hafter (v : V × ((k : Fin q) → Z k)) :
      M v.1 * (∏ k, L v.1 k (v.2 k)) = sourceRGRawOccurrenceRegionIntegrand hS hSR slices a i mask A Y φ π σ v.1 v.2 := by
    change (jetKernelOneStepInputProduct a U v.1 * (Equiv.Perm.sign σ : ℂ) * X v.1) *
      (∏ k, L v.1 k (v.2 k)) =
      jetKernelOneStepInputProduct a U v.1 *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k, L v.1 k (v.2 k)) * X v.1
    ring
  have hnorm : Summable (fun v : V × ((k : Fin q) → Z k) =>
      ‖sourceRGRawOccurrenceRegionIntegrand hS hSR slices a i mask A Y φ π σ v.1 v.2‖) :=
    hsplit.congr (fun v => congrArg norm (hafter v))
  refine ⟨?_, hnorm, ?_⟩
  · refine hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    change ‖jetWickMatchingTerm a g U σ v * X v‖ ≤ _
    rw [hbefore, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_prod]
    have hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ := hconn
    have h := jetKernelOneStep_wickPermutation_le_majorant (q := q) (n := n)
      a heven (G v) T hT (hGG v) σ
    simpa only [ite_eq_left hc, gaussianMomentCoefficient, norm_mul, norm_prod,
      hsign, one_mul] using h
  change (∑' v : V, jetWickMatchingTerm a g U σ v * X v) = _
  calc
    _ = ∑' v : V, M v * ∏ k, G v (σ k) k := tsum_congr hbefore
    _ = ∑' v : V × ((k : Fin q) → Z k), M v.1 * ∏ k, L v.1 k (v.2 k) := he
    _ = ∑' v : V × ((k : Fin q) → Z k), sourceRGRawOccurrenceRegionIntegrand hS hSR slices a i mask A Y φ π σ v.1 v.2 :=
      tsum_congr hafter

end TiltedIsing.Impl.RG

end
