-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalKernels
public import TiltedIsing.Impl.RG.FirstIntegrationExternalCutoff
public import TiltedIsing.Impl.RG.FirstIntegrationExternalTorusLink
public import TiltedIsing.Impl.RG.FirstIntegrationSelectedContraction
import Mathlib.Tactic

/-! # The external-field decay node

Source: Step 1 of the proof of Proposition 5.12 [`st:first-external`]. The kernels below are the
actual inverse transforms of ζ_d and μζ_d, and their relation to the
three-neighbor Kasteleyn operation is proved by Fourier linearity.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The two-chart physical external symbol is continuous and compactly supported. -/
theorem firstIntegrationExternalSymbol_regular (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (d : ℝ) (hd : 0 < d) (j : Fin 2) :
    Continuous (fun k => (kasteleynSymbol w k)^(j : ℕ)*firstIntegrationExternalCutoffSymbol w ζ d k) ∧
      HasCompactSupport (fun k => (kasteleynSymbol w k)^(j : ℕ)*firstIntegrationExternalCutoffSymbol w ζ d k) := by
  obtain ⟨hp,hpc⟩ := firstIntegrationExternalChart_regular w hζ hc d hd (liquidRootPlus w) j
  obtain ⟨hm,hmc⟩ := firstIntegrationExternalChart_regular w hζ hc d hd (liquidRootMinus w) j
  have he : (fun k => (kasteleynSymbol w k)^(j : ℕ)*firstIntegrationExternalCutoffSymbol w ζ d k) =
      (firstIntegrationExternalChartSymbol w ζ d (liquidRootPlus w) j)+
        (firstIntegrationExternalChartSymbol w ζ d (liquidRootMinus w) j) := by
    funext k
    exact mul_add _ _ _
  rw [he]
  exact ⟨hp.add hm,hpc.add hmc⟩

/-- Applying the actual finite-neighbor Kasteleyn operator to the
ordinary external kernel gives the interior-black kernel, Step 1 of the proof of Proposition 5.12 [`st:first-external`]. -/
theorem firstIntegrationExternalKernel_neighbor (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (d : ℝ) (hd : 0 < d) (x : ℤ × ℤ) :
    (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ)*
      firstIntegrationExternalKernel w ζ d 0 (fatPatternSymbolNeighbor x r)) =
        firstIntegrationExternalKernel w ζ d 1 x := by
  let m := firstIntegrationExternalCutoffSymbol w ζ d
  have hm : Continuous m ∧ HasCompactSupport m := by
    simpa only [Fin.val_zero,pow_zero,one_mul] using
      firstIntegrationExternalSymbol_regular w hζ hc d hd 0
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have he (r : Fin 3) : fatPatternSymbolNeighbor x r = x+o r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor,o]
  have hi (z : ℤ × ℤ) : Integrable (fun k => m k*correctGramCharacter z k)
      (volume.prod volume) :=
    (hm.1.mul (by fun_prop [correctGramCharacter])).integrable_of_hasCompactSupport hm.2.mul_right
  have hh (r : Fin 3) (k : ℝ × ℝ) :
      correctGramCharacter (fatPatternSymbolNeighbor x r) k =
        correctGramCharacter x k*correctGramCharacter (o r) k := by
    rw [he,selectedPatchCharacter_add]
  have hexpand (k : ℝ × ℝ) :
      (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ)*
        (m k*correctGramCharacter (fatPatternSymbolNeighbor x r) k)) =
      kasteleynSymbol w k*m k*correctGramCharacter x k := by
    simp_rw [hh]
    rw [← selectedPatchCharacter_symbol w k]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  unfold firstIntegrationExternalKernel shellInverseFourierInterpolation
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul]
  change (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ)*
    ((((2*Real.pi)^2 : ℝ)⁻¹) • ∫ k, m k*correctGramCharacter (fatPatternSymbolNeighbor x r) k
      ∂(volume.prod volume))) =
    (((2*Real.pi)^2 : ℝ)⁻¹) • ∫ k, kasteleynSymbol w k*m k*correctGramCharacter x k
      ∂(volume.prod volume)
  simp_rw [mul_smul_comm,← integral_const_mul]
  rw [← Finset.smul_sum,← integral_finsetSum]
  · congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hexpand
  · intro r _
    exact (hi _).const_mul _

/-- `st:first-external` (Step 1 of the proof of Proposition 5.12 [`st:first-external`]): the ordinary and actual
interior-black kernels have weighted costs `C` and `Cd` and stretched
exponential decay. The common constants are independent of `d`, and the
Kasteleyn identity links the second kernel to the transformed black form. -/
theorem firstExternalNode (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hplateau : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      (∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d →
        6*d < ‖liquidRootPlus w-liquidRootMinus w‖ → ∀ k,
        firstIntegrationExternalCutoffSymbol w ζ (2*d) k*(D.chi k : ℂ) = (D.chi k : ℂ)) ∧
      (∀ x : ℤ × ℤ, (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ)*
        firstIntegrationExternalKernel w ζ (2*d) 0 (fatPatternSymbolNeighbor x r)) =
          firstIntegrationExternalKernel w ζ (2*d) 1 x) ∧
      (d < firstIntegrationBoundaryScale w/2 → ∀ (j : Fin 2) (x : ℤ × ℤ),
        firstIntegrationExternalKernel w ζ (2*d) j x = normalizedFourierInverse
          (fun k => (kasteleynSymbol w k)^(j : ℕ)*firstIntegrationExternalCutoffSymbol w ζ (2*d) k) x) ∧
      ∀ (j : Fin 2) (a : ℝ), a < c₀*Real.sqrt d/2 →
      (∀ x, ‖firstIntegrationExternalKernel w ζ (2*d) j x‖ ≤ C*d^((j : ℕ)+2)*
        Real.exp (-c₀*Real.sqrt (d*momentumNorm (x.1,x.2)))) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x*‖firstIntegrationExternalKernel w ζ (2*d) j x‖) ∧
      firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ (2*d) j) ≤ C*d^(j : ℕ) := by
  obtain ⟨C,c,hC,hc,hb⟩ := firstIntegrationExternalKernel_bounds w hζ hs
  refine ⟨8*C,c,by positivity,hc,?_⟩
  intro d hd hd₁
  have h2d : 0 < 2*d := by positivity
  have h2d₁ : 2*d ≤ 1 := by linarith
  refine ⟨?_,fun x => firstIntegrationExternalKernel_neighbor w hζ.1
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs) (2*d) h2d x,?_,?_⟩
  · intro D hw he hsep k
    subst w
    rw [← he] at hsep ⊢
    exact firstIntegrationExternalCutoffSymbol_mul_chi D hplateau hs hsep k
  · intro hsmall j x
    exact firstIntegrationExternalKernel_eq_normalizedInverse w hs (2*d) h2d (by linarith) j x
  · intro j a ha
    have hweight : a ≤ c*Real.sqrt (2*d)/2 := by
      have hh := Real.sqrt_le_sqrt (show d ≤ 2*d by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hh hc.le]
    obtain ⟨hp,hsum,ht⟩ := hb (2*d) h2d h2d₁ j a hweight
    have hscale : (2*d)^((j : ℕ)+2) ≤ 8*d^((j : ℕ)+2) := by
      fin_cases j <;> norm_num [mul_pow] <;> nlinarith [sq_nonneg d]
    have hscale₀ : (2*d)^(j : ℕ) ≤ 8*d^(j : ℕ) := by
      fin_cases j <;> norm_num <;> linarith
    refine ⟨?_,hsum,?_⟩
    · intro x
      apply (hp x).trans
      apply mul_le_mul
      · nlinarith [mul_le_mul_of_nonneg_left hscale hC.le]
      · apply Real.exp_le_exp.mpr
        have hh := Real.sqrt_le_sqrt
          (show d*momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) ≤
            (2*d)*momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) by
              nlinarith [mul_nonneg hd.le (momentumNorm_nonneg ((x.1 : ℝ),(x.2 : ℝ)))])
        nlinarith [mul_le_mul_of_nonneg_left hh hc.le]
      · exact (Real.exp_pos _).le
      · positivity
    · exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_left hscale₀ hC.le])

end TiltedIsing.Impl.RG
