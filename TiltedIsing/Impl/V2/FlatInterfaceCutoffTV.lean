-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.FlatInterfaceCutoffLaw
public import TiltedIsing.Impl.Transfer.InterfaceHeightCutoffTVProof
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceCutoffLimit
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceEnergyMoment
import TiltedIsing.Impl.Transfer.IsingTheoremConditionalPartitionBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Total variation for flat-wall interface cutoffs -/

@[expose] public section

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal

namespace TiltedIsing.V2

/-- The flat-wall translate count as a reweighting of the rooted interface law. -/
noncomputable def flatInterfaceRatio {n Θ₁ Θ₂ : ℕ+} (M : ℕ+)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  (flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ) /
    (2 * (M : ℕ))

/-- The flat translate count controls its mean reweighting error, including the
wall-margin term in the flat-to-tilted sandwich. -/
theorem flatInterface_error_of_areaMoment (s : ℝ) (hs : 0 ≤ s)
    (n Θ₁ Θ₂ : ℕ+) (_hn : 3 ≤ (n : ℕ))
    (h₁ : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s)
    (h₂ : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s)
    (M : ℕ+) (hM : flatInterfaceTranslateMargin Θ₁ Θ₂ ≤ (M : ℕ))
    (p : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ)
    (hp : ∀ I, 0 ≤ p I) (hpSum : Summable p) (hpOne : ∑' I, p I = 1)
    (harea : Summable (fun I => p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ))) :
    Summable (fun I => p I * |flatInterfaceRatio M I - 1|) ∧
    (∑' I, p I * |flatInterfaceRatio M I - 1|) ≤
      (((1 + 2*s) * (∑' I, p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) +
        (1 + (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ))) / (M : ℕ)) := by
  let K : ℝ := 1 + 2*s
  let B : ℝ := 1 + (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ)
  let a : ℝ := K / (M : ℕ)
  let b : ℝ := B / (M : ℕ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hMpos : 0 < (2 : ℝ) * (M : ℕ) := by positivity
  have hpoint (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      p I * |flatInterfaceRatio M I - 1| ≤
        (p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) * a + p I * b := by
    obtain ⟨N, hN, hNB⟩ := I.1.2
    have hcount := flatInterfaceTranslateCount_bound n Θ₁ Θ₂ N I.1.1 hN hNB
      (M : ℕ) hM
    have hE : 0 ≤ (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by positivity
    have hslope : 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) +
        ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ 1 + 2*s := by linarith
    have hcount' :
        |(flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ) -
            2 * (M : ℕ)| ≤ 2*K * (TiltedIsing.isingEnergy n I.1.1 : ℝ) + 2*B := by
      have hmain := mul_le_mul_of_nonneg_right hslope hE
      dsimp [K, B]
      nlinarith [hcount, hmain]
    have hratio : |flatInterfaceRatio M I - 1| =
        |(flatInterfaceTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ) -
            2 * (M : ℕ)| / (2 * (M : ℕ)) := by
      unfold flatInterfaceRatio
      rw [div_sub_one hMpos.ne', abs_div, abs_of_pos hMpos]
    rw [hratio]
    have hdiv := div_le_div_of_nonneg_right hcount' hMpos.le
    have hpnonneg := hp I
    calc
      _ ≤ p I * ((2*K * (TiltedIsing.isingEnergy n I.1.1 : ℝ) +
          2*B) / (2 * (M : ℕ))) := mul_le_mul_of_nonneg_left hdiv hpnonneg
      _ = _ := by dsimp [a, b]; ring
  have hmajor : Summable (fun I =>
      (p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) * a + p I * b) := by
    exact (harea.mul_right a).add (hpSum.mul_right b)
  have herr : Summable (fun I => p I * |flatInterfaceRatio M I - 1|) :=
    Summable.of_nonneg_of_le (fun I => mul_nonneg (hp I) (abs_nonneg _)) hpoint hmajor
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ∑' I, ((p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) * a + p I * b) :=
      herr.tsum_le_tsum hpoint hmajor
    _ = K * (∑' I, p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) /
          (M : ℕ) + B / (M : ℕ) := by
      rw [Summable.tsum_add (harea.mul_right a) (hpSum.mul_right b),
        tsum_mul_right, tsum_mul_right, hpOne]
      dsimp [a, b]
      ring
    _ = _ := by dsimp [K, B]; ring

end TiltedIsing.V2

end
