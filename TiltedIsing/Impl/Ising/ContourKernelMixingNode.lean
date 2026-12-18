-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeFixedMixing
public import TiltedIsing.Impl.Ising.ContourKernelMixingBoundedSeparation
public import TiltedIsing.Impl.Ising.ContourKernelFiniteHeightFixedMixing

import Mathlib.Tactic

/-! # The shared fixed-reference mixing bound

The full-lattice, matching-sector local-limit, and finite-height cutoff kernels share constants
independent of the reference, period, and cutoff (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
attribute [local instance] Classical.propDecidable

private theorem contourKernelMixing_scale_bound
    (C₀ C c₀ c β : ℝ) (d N : ℕ) (Bf Bg : ℝ)
    (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ C) (hc : c ≤ c₀) (hβ : 0 ≤ β)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) :
    C₀ * Bf * Bg * (N : ℝ) * Real.exp (-c₀ * β * d) ≤
      C * Bf * Bg * (N : ℝ) * Real.exp (-c * β * d) := by
  have hq : 0 ≤ Bf * Bg * (N : ℝ) := by positivity
  have hexp : Real.exp (-c₀ * β * (d : ℝ)) ≤ Real.exp (-c * β * (d : ℝ)) :=
    Real.exp_le_exp.mpr (by
      have hscale : c * β * (d : ℝ) ≤ c₀ * β * (d : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc hβ) (Nat.cast_nonneg _)
      linarith)
  calc
    C₀ * Bf * Bg * (N : ℝ) * Real.exp (-c₀ * β * d) =
        C₀ * (Bf * Bg * (N : ℝ)) * Real.exp (-c₀ * β * d) := by ring
    _ ≤ C₀ * (Bf * Bg * (N : ℝ)) * Real.exp (-c * β * d) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC₀ hq)
    _ ≤ C * (Bf * Bg * (N : ℝ)) * Real.exp (-c * β * d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hq)
        (Real.exp_nonneg _)
    _ = C * Bf * Bg * (N : ℝ) * Real.exp (-c * β * d) := by ring

private theorem contourKernelMixing_shifted_scale_bound
    (C₀ C c₀ c β : ℝ) (d N : ℕ) (Bf Bg : ℝ)
    (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ C) (hc : 2 * c ≤ c₀) (hcpos : 0 < c)
    (hβ : 0 ≤ β) (hd : 1 ≤ d)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) :
    C₀ * Bf * Bg * (N : ℝ) * Real.exp (-c₀ * β * d) ≤
      C * Bf * Bg * (N : ℝ) * Real.exp (-c * β * ((d : ℝ) + 1)) := by
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdplus : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
  have hcβ : 0 ≤ c * β := mul_nonneg hcpos.le hβ
  have hdecay : c * β * ((d : ℝ) + 1) ≤ c₀ * β * (d : ℝ) := by
    calc
      c * β * ((d : ℝ) + 1) ≤ (2 * c) * β * (d : ℝ) := by
        have hleft := mul_le_mul_of_nonneg_left hdplus hcβ
        nlinarith
      _ ≤ c₀ * β * (d : ℝ) := by
        have hrightfactor : 0 ≤ β * (d : ℝ) :=
          mul_nonneg hβ (Nat.cast_nonneg d)
        have hright := mul_le_mul_of_nonneg_right hc hrightfactor
        nlinarith
  have hexp : Real.exp (-c₀ * β * (d : ℝ)) ≤
      Real.exp (-c * β * ((d : ℝ) + 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [hdecay])
  have hfactor : 0 ≤ Bf * Bg * (N : ℝ) := by positivity
  calc
    C₀ * Bf * Bg * (N : ℝ) * Real.exp (-c₀ * β * d) =
        C₀ * (Bf * Bg * (N : ℝ)) * Real.exp (-c₀ * β * d) := by ring
    _ ≤ C₀ * (Bf * Bg * (N : ℝ)) * Real.exp (-c * β * ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC₀ hfactor)
    _ ≤ C * (Bf * Bg * (N : ℝ)) * Real.exp (-c * β * ((d : ℝ) + 1)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hfactor) (Real.exp_nonneg _)
    _ = C * Bf * Bg * (N : ℝ) * Real.exp (-c * β * ((d : ℝ) + 1)) := by ring

/-- with one common pair of decay constants for the full-lattice, periodic local-limit,
and finite-height cutoff kernels (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem isingContourKernel_mixing_fixedReference_commonConstants :
    ∃ β₀ : ℝ,
      ∃ hβ₀full : fullLatticeContourKernelThreshold ≤ β₀,
        ∃ hβ₀periodic : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
          ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
            (∀ (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
              (A B : Finset Cube) (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ planarDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (fullLatticeContourKernelWindowMeasure β
                  (le_trans hβ₀full hβ) reference W)
                (fun s : W → Bool => f (fun a : A =>
                  s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool => g (fun b : B =>
                  s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * ((d : ℝ) + 1))) ∧
            (∀ (β : ℝ) (hβ : β₀ ≤ β)
              (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B,
                ¬ matchingCylinderDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                  β (le_trans hβ₀periodic hβ) n Θ₁ Θ₂ M reference W)
                (fun s : W → Bool => f (fun a : A =>
                  s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool => g (fun b : B =>
                  s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * ((d : ℝ) + 1))) ∧
            (∀ (β : ℝ) (hβ : β₀ ≤ β)
              (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B,
                ¬ matchingCylinderDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                ((matchingSectorFiniteHeightReferenceWindowPMF
                  β M hM H reference W).toMeasure)
                (fun s : W → Bool => f (fun a : A =>
                  s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool => g (fun b : B =>
                  s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * ((d : ℝ) + 1))) := by
  obtain ⟨βF, hβF, CF, cF, hFpos, hCF, hcF, hfull⟩ :=
    fullLatticeContourKernel_mixing_all_separations
  obtain ⟨βP, hβP, CP, cP, hPpos, hCP, hcP, hperiodic⟩ :=
    matchingSectorFixedReferenceLocalLimit_mixing_all_separations
  obtain ⟨βH, CH, cH, hHpos, hCH, hcH, hcutoff⟩ :=
    matchingSectorFiniteHeightReferenceWindow_mixing_all_separations
  obtain ⟨βFB, _hβFB, CFB, cFB, _hFBpos, hCFB, hcFB, hfullBounded⟩ :=
    fullLatticeContourKernel_boundedCovariance
  obtain ⟨βPB, _hβPB, CPB, cPB, _hPBpos, hCPB, hcPB, hperiodicBounded⟩ :=
    matchingSectorFixedReferenceLocalLimit_boundedCovariance
  obtain ⟨βHB, CHB, cHB, _hHBpos, hCHB, hcHB, hcutoffBounded⟩ :=
    matchingSectorFiniteHeightReferenceWindow_boundedCovariance
  let β₀ := max βF (max βP (max βH (max βFB (max βPB βHB))))
  let C := CF + CP + CH + CFB + CPB + CHB
  let c := min (cF / 2) (min (cP / 2) (min (cH / 2) (min cFB (min cPB cHB))))
  have hβF0 : βF ≤ β₀ := by dsimp [β₀]; exact le_max_left _ _
  have hβP0 : βP ≤ β₀ := by
    dsimp [β₀]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hβH0 : βH ≤ β₀ := by
    dsimp [β₀]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβFB0 : βFB ≤ β₀ := by
    dsimp [β₀]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβPB0 : βPB ≤ β₀ := by
    dsimp [β₀]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hβHB0 : βHB ≤ β₀ := by
    dsimp [β₀]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hβ₀full : fullLatticeContourKernelThreshold ≤ β₀ :=
    le_trans hβF hβF0
  have hβ₀periodic : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_trans hβP hβP0
  have hβ₀pos : 0 < β₀ := lt_of_lt_of_le hFpos hβF0
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hcFhalf : c ≤ cF / 2 := by dsimp [c]; exact min_le_left _ _
  have hcPhalf : c ≤ cP / 2 := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hcHhalf : c ≤ cH / 2 := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcFB : c ≤ cFB := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hcPB : c ≤ cPB := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hcHB : c ≤ cHB := by
    dsimp [c]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have h2cF : 2 * c ≤ cF := by linarith
  have h2cP : 2 * c ≤ cP := by linarith
  have h2cH : 2 * c ≤ cH := by linarith
  refine ⟨β₀, hβ₀full, hβ₀periodic, C, c, hβ₀pos, hCpos, hcpos,
    ⟨?_, ?_, ?_⟩⟩
  · intro β hβ reference A B d hsep f g Bf Bg hBf hBg hf hg
    have hβF' : βF ≤ β := le_trans hβF0 hβ
    have hβFB' : βFB ≤ β := le_trans hβFB0 hβ
    have hβnonneg : 0 ≤ β := le_trans hβ₀pos.le hβ
    by_cases hd : d = 0
    · have hsmall := hfullBounded β hβFB' reference A B f g Bf Bg hBf hBg hf hg
      have hexp : Real.exp (-cFB * β) ≤
          Real.exp (-c * β * ((d : ℝ) + 1)) := by
        rw [hd]
        have hmul := mul_le_mul_of_nonneg_right hcFB hβnonneg
        have harg : -cFB * β ≤ -c * β := by nlinarith
        simpa using (Real.exp_le_exp.mpr harg)
      have hCbound : CFB ≤ C := by dsimp [C]; linarith [hCF, hCP, hCH, hCPB, hCHB]
      have hfactor : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg hBf hBg) (Nat.cast_nonneg (A.card + B.card))
      calc
        _ ≤ CFB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * ((d : ℝ) + 1)) := by
          exact le_trans hsmall (mul_le_mul_of_nonneg_left hexp (by positivity))
        _ ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * ((d : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          calc
            CFB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) =
                CFB * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) := by ring
            _ ≤ C * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hCbound hfactor
            _ = C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by ring
    · have hdpos : 1 ≤ d := by omega
      have hbound := hfull β hβF' reference A B d hsep f g Bf Bg hBf hBg hf hg
      have hscale := contourKernelMixing_shifted_scale_bound CF C cF c β d
        (A.card + B.card) Bf Bg hCF.le
        (by dsimp [C]; linarith [hCP, hCH, hCFB, hCPB, hCHB]) h2cF hcpos
        hβnonneg hdpos hBf hBg
      exact hbound.trans (by simpa [Nat.cast_add] using hscale)
  · intro β hβ n Θ₁ Θ₂ M hM reference A B d hsep f g Bf Bg hBf hBg hf hg
    have hβP' : βP ≤ β := le_trans hβP0 hβ
    have hβPB' : βPB ≤ β := le_trans hβPB0 hβ
    have hβnonneg : 0 ≤ β := le_trans hβ₀pos.le hβ
    by_cases hd : d = 0
    · have hsmall := hperiodicBounded β hβPB' n Θ₁ Θ₂ M hM reference A B
        f g Bf Bg hBf hBg hf hg
      have hexp : Real.exp (-cPB * β) ≤
          Real.exp (-c * β * ((d : ℝ) + 1)) := by
        rw [hd]
        have hmul := mul_le_mul_of_nonneg_right hcPB hβnonneg
        have harg : -cPB * β ≤ -c * β := by nlinarith
        simpa using (Real.exp_le_exp.mpr harg)
      have hCbound : CPB ≤ C := by dsimp [C]; linarith [hCF, hCP, hCH, hCFB, hCHB]
      have hfactor : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg hBf hBg) (Nat.cast_nonneg (A.card + B.card))
      calc
        _ ≤ CPB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * ((d : ℝ) + 1)) := by
          exact le_trans hsmall (mul_le_mul_of_nonneg_left hexp (by positivity))
        _ ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * ((d : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          calc
            CPB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) =
                CPB * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) := by ring
            _ ≤ C * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hCbound hfactor
            _ = C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by ring
    · have hdpos : 1 ≤ d := by omega
      have hbound := hperiodic β hβP' n Θ₁ Θ₂ M hM reference A B d hsep
        f g Bf Bg hBf hBg hf hg
      have hscale := contourKernelMixing_shifted_scale_bound CP C cP c β d
        (A.card + B.card) Bf Bg hCP.le
        (by dsimp [C]; linarith [hCF, hCH, hCFB, hCPB, hCHB]) h2cP hcpos
        hβnonneg hdpos hBf hBg
      exact hbound.trans (by simpa [Nat.cast_add] using hscale)
  · intro β hβ n Θ₁ Θ₂ M hM H reference A B d hsep f g Bf Bg hBf hBg hf hg
    have hβH' : βH ≤ β := le_trans hβH0 hβ
    have hβHB' : βHB ≤ β := le_trans hβHB0 hβ
    have hβnonneg : 0 ≤ β := le_trans hβ₀pos.le hβ
    by_cases hd : d = 0
    · have hsmall := hcutoffBounded β hβHB' n Θ₁ Θ₂ M hM H reference A B
        f g Bf Bg hBf hBg hf hg
      have hexp : Real.exp (-cHB * β) ≤
          Real.exp (-c * β * ((d : ℝ) + 1)) := by
        rw [hd]
        have hmul := mul_le_mul_of_nonneg_right hcHB hβnonneg
        have harg : -cHB * β ≤ -c * β := by
          calc
            -cHB * β = -(cHB * β) := by ring
            _ ≤ -(c * β) := neg_le_neg hmul
            _ = -c * β := by ring
        have hexp' : Real.exp (-cHB * β) ≤ Real.exp (-c * β) :=
          Real.exp_le_exp.mpr harg
        simpa only [Nat.cast_zero, zero_add, mul_one] using hexp'
      have hCbound : CHB ≤ C := by dsimp [C]; linarith [hCF, hCP, hCH, hCFB, hCPB]
      have hfactor : 0 ≤ Bf * Bg * ((A.card + B.card : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg hBf hBg) (Nat.cast_nonneg (A.card + B.card))
      have hcoef : 0 ≤ CHB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by
        calc
          CHB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) =
              CHB * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) := by ring
          _ ≥ 0 := mul_nonneg hCHB.le hfactor
      calc
        _ ≤ CHB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * ((d : ℝ) + 1)) := by
          exact le_trans hsmall
            (mul_le_mul_of_nonneg_left hexp hcoef)
        _ ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
            Real.exp (-c * β * ((d : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          calc
            CHB * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) =
                CHB * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) := by ring
            _ ≤ C * (Bf * Bg * ((A.card + B.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hCbound hfactor
            _ = C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) := by ring
    · have hdpos : 1 ≤ d := by omega
      have hbound := hcutoff β hβH' n Θ₁ Θ₂ M hM H reference A B d hsep
        f g Bf Bg hBf hBg hf hg
      have hscale := contourKernelMixing_shifted_scale_bound CH C cH c β d
        (A.card + B.card) Bf Bg hCH.le
        (by dsimp [C]; linarith [hCF, hCP, hCFB, hCPB, hCHB]) h2cH hcpos
        hβnonneg hdpos hBf hBg
      exact hbound.trans (by simpa [Nat.cast_add] using hscale)

/- Statement — `isingContourKernel_mixing_fixedReference_commonConstants`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; node `prop:ising-contour-kernel#mixing`, part (a)).

Verbatim Lean statement:

```lean
theorem isingContourKernel_mixing_fixedReference_commonConstants :
    ∃ β₀ : ℝ,
      ∃ hβ₀full : fullLatticeContourKernelThreshold ≤ β₀,
        ∃ hβ₀periodic : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
          ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
            (∀ (β : ℝ) (hβ : β₀ ≤ β) (reference : Cube → Bool)
              (A B : Finset Cube) (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ planarDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (fullLatticeContourKernelWindowMeasure β
                  (le_trans hβ₀full hβ) reference W)
                (fun s : W → Bool => f (fun a : A =>
                  s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool => g (fun b : B =>
                  s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * ((d : ℝ) + 1))) ∧
            (∀ (β : ℝ) (hβ : β₀ ≤ β)
              (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B,
                ¬ matchingCylinderDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                  β (le_trans hβ₀periodic hβ) n Θ₁ Θ₂ M reference W)
                (fun s : W → Bool => f (fun a : A =>
                  s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool => g (fun b : B =>
                  s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * ((d : ℝ) + 1))) ∧
            (∀ (β : ℝ) (hβ : β₀ ≤ β)
              (n Θ₁ Θ₂ : ℕ+)
              (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
              (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
              (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
              (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
              (d : ℕ)
              (hsep : ∀ a ∈ A, ∀ b ∈ B,
                ¬ matchingCylinderDistanceWithin a b d)
              (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
              (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
              (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
              let W := A ∪ B
              |jointLimitCovariance
                ((matchingSectorFiniteHeightReferenceWindowPMF
                  β M hM H reference W).toMeasure)
                (fun s : W → Bool => f (fun a : A =>
                  s ⟨a.val, Finset.mem_union_left B a.property⟩))
                (fun s : W → Bool => g (fun b : B =>
                  s ⟨b.val, Finset.mem_union_right A b.property⟩))|
                ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
                  Real.exp (-c * β * ((d : ℝ) + 1)))
```

- `β₀` and the lower-threshold witnesses precede all window and interface data.
- The first conjunct is the full-lattice fixed-reference kernel bound.
- The second conjunct is the matching-sector periodic local-limit kernel bound.
- The third conjunct is the finite-height cutoff kernel bound, uniform in `H`.
- `C,c` are shared by all three estimates and hence independent of the interface, cutoff, and
  periods, as required by the source. -/

end TiltedIsing.Impl.Ising
end
