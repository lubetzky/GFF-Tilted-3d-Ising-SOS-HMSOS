-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBand
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # From interface area moments to band reweighting error
the proof of Proposition 6.19 [`prop:physical-interface-law`]. This helper isolates the geometric expectation estimate;
it does not assume the still-unassembled perturbed physical law is finite.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface
noncomputable section

/-- The source reweighting `r_M=b_M/(2M)`, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceBandRatio {n Θ₁ Θ₂ : ℕ+}
    (M : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ :=
  (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ) / (2*(M : ℕ))

/-- For any actual rooted probability mass with an integrable area, the
translate-count theorem controls the mean absolute reweighting error.
This is a conditional proof ingredient, not `eq:interface-height-cutoff-tv`.
The constant is explicit and uniform under the two upper slope bounds.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterface_band_error_of_areaMoment (s : ℝ) (hs : 0 ≤ s)
    (n Θ₁ Θ₂ : ℕ+)
    (h₁ : ((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s)
    (h₂ : ((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s)
    (M : ℕ+) (p : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ)
    (hp : ∀ I, 0 ≤ p I) (hpSum : Summable p) (hpOne : ∑' I, p I = 1)
    (harea : Summable (fun I => p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ))) :
    Summable (fun I => p I * |physicalInterfaceBandRatio M I - 1|) ∧
    (∑' I, p I * |physicalInterfaceBandRatio M I - 1|) ≤
      ((4+4*s)/(2*(M : ℕ))) *
        ((∑' I, p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) + 1) := by
  let K : ℝ := 4+4*s
  let a : ℝ := K/(2*(M : ℕ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 < (2 : ℝ)*(M : ℕ) := by positivity
  have hpoint (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
      p I * |physicalInterfaceBandRatio M I - 1| ≤
        (p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ) + p I) * a := by
    obtain ⟨N,hN,hNB⟩ := I.1.2
    have hcount := interfaceBandTranslateCount_bound n Θ₁ Θ₂ N I.1.1 hN hNB M
    have hA : 0 ≤ (TiltedIsing.isingEnergy n I.1.1 : ℝ) := by positivity
    have hcoef : 1 + ((Θ₁ : ℕ) : ℝ)/(n : ℕ) +
        ((Θ₂ : ℕ) : ℝ)/(n : ℕ) ≤ 1+2*s := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hA
    have hcount' : |(interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ) -
        2*(M : ℕ)| ≤ K*((TiltedIsing.isingEnergy n I.1.1 : ℝ)+1) := by
      dsimp [K]
      nlinarith
    have hid : |physicalInterfaceBandRatio M I - 1| =
        |(interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M : ℝ) - 2*(M : ℕ)| /
          (2*(M : ℕ)) := by
      unfold physicalInterfaceBandRatio
      rw [div_sub_one hM.ne', abs_div, abs_of_pos hM]
    rw [hid]
    have hdiv := div_le_div_of_nonneg_right hcount' hM.le
    calc
      _ ≤ p I * (K*((TiltedIsing.isingEnergy n I.1.1 : ℝ)+1)/(2*(M : ℕ))) :=
        mul_le_mul_of_nonneg_left hdiv (hp I)
      _ = _ := by dsimp [a]; ring
  have hmajor := (harea.add hpSum).mul_right a
  have herr : Summable (fun I => p I * |physicalInterfaceBandRatio M I - 1|) :=
    Summable.of_nonneg_of_le (fun I => mul_nonneg (hp I) (abs_nonneg _)) hpoint hmajor
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ∑' I, (p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ) + p I)*a :=
      herr.tsum_le_tsum hpoint hmajor
    _ = a*((∑' I, p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) + 1) := by
      rw [tsum_mul_right, harea.tsum_add hpSum, hpOne]
      ring

end
end TiltedIsing.Impl.Transfer
