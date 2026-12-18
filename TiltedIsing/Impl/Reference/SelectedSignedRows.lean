-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedInitialColumn
public import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.NativeSignedRowsLimit
import TiltedIsing.Impl.Reference.SelectedAllDepthComparison
import TiltedIsing.Impl.Reference.NativeUVCalibratedSeed
import Mathlib.Tactic

/-! # The selected signed receiving recurrence on the ordinary comparison disc -/

public section

open Filter Finset Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed receiving recurrence and the ordinary carry comparison hold
on the same disc. Both column limits retain their finite-volume identities. -/
theorem selectedNativeSignedRows_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let ι := W.weights × DressedSourceParameter s.val b
      let D := packet7C3SelectedChart P
      ∃ (d A : ℝ), 0 < d ∧ 0 < A ∧
      (∀ i,
        (∀ g : ℝ, |g| < d → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
          ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
        (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 d)) ∧
        ∀ j g, g ∈ ball (0 : ℂ) d →
          ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
          ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j) ∧
      ∃ (k : ι → ℤˣ → ℕ → ℕ → ℂ → ℂ) (u : ι → ℤˣ → ℕ → ℂ → ℂ),
      (∀ i w g, g ∈ ball (0 : ℂ) d → ∀ j t, t ≤ j →
        Tendsto (fun L => nativeBirthColumn (D i) g w L j t) atTop (𝓝 (k i w j t g))) ∧
      (∀ i w g, g ∈ ball (0 : ℂ) d → ∀ j,
        Tendsto (fun L => nativeInitialColumn (D i) g w L j) atTop (𝓝 (u i w j g))) ∧
      ∀ i w g, g ∈ ball (0 : ℂ) d → ∀ j,
        packet7C3ComplexDensity (D i) g (j+1) w =
          nativeCarry (D i) j g * packet7C3ComplexDensity (D i) g j w +
          ∑ l ∈ range (j+1), (k i w j (j-l) g + if l = j then u i w j g else 0) *
            packet7C3ComplexDensity (D i) g (j-l) w := by
  obtain ⟨S₁, hS₁, hColumns⟩ := selectedNativeColumns_tendsto_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hComparison⟩ := selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs ι D
  obtain ⟨d₁, hd₁, hCols⟩ := hColumns P (hs.trans (min_le_left ..))
  obtain ⟨d₂, A, hd₂, hA, hOrd⟩ := hComparison P (hs.trans (min_le_right ..))
  obtain ⟨d₃, hd₃, hGuards⟩ := selectedNativeUVRestart_initialColumn_guards P
  obtain ⟨d₄, hd₄, hZero⟩ := selectedNativeFiniteDensity_zero_tendsto P
  let d := min d₁ (min d₂ (min d₃ (min d₄ ((1 / 2) / A))))
  have hd : 0 < d := lt_min hd₁ (lt_min hd₂ (lt_min hd₃ (lt_min hd₄ (by positivity))))
  let k (i : ι) (w : ℤˣ) (j t : ℕ) (g : ℂ) :=
    limUnder atTop (fun L => nativeBirthColumn (D i) g w L j t)
  let u (i : ι) (w : ℤˣ) (j : ℕ) (g : ℂ) :=
    limUnder atTop (fun L => nativeInitialColumn (D i) g w L j)
  have hk i w g (hg : g ∈ ball (0 : ℂ) d) (j t : ℕ) (ht : t ≤ j) :
      Tendsto (fun L => nativeBirthColumn (D i) g w L j t) atTop (𝓝 (k i w j t g)) := by
    obtain ⟨v, hv⟩ := (hCols i w g (ball_subset_ball (by dsimp [d]; simp) hg)).2 j t ht
    have he : k i w j t g = v := hv.limUnder_eq
    rw [he]
    exact hv
  have hu i w g (hg : g ∈ ball (0 : ℂ) d) j :
      Tendsto (fun L => nativeInitialColumn (D i) g w L j) atTop (𝓝 (u i w j g)) := by
    obtain ⟨v, hv⟩ := (hCols i w g (ball_subset_ball (by dsimp [d]; simp) hg)).1 j
    have he : u i w j g = v := hv.limUnder_eq
    rw [he]
    exact hv
  have hsub : ball (0 : ℂ) d ⊆ ball 0 d₂ := ball_subset_ball (by dsimp [d]; simp)
  refine ⟨d, A, hd, hA, ?_, k, u, hk, hu, ?_⟩
  · intro i
    exact ⟨fun g hg => (hOrd i).1 g (hg.trans_le (by dsimp [d]; simp)),
      fun j => ((hOrd i).2.1 j).mono hsub, fun j g hg => (hOrd i).2.2 j g (hsub hg)⟩
  · intro i w g hg
    obtain ⟨hdiv₀, hCal, _⟩ := hGuards i w g (ball_subset_ball (by dsimp [d]; simp) hg)
    have hdiv (j : ℕ) : nativeDivisor (D i) g j ≠ 0 := by
      cases j with
      | zero => exact hdiv₀
      | succ j =>
        intro h
        have hnorm := (mem_ball_zero_iff.mp hg).trans_le
          (show d ≤ (1/2)/A from by dsimp [d]; simp)
        have hsmall : A * ‖g‖ < 1/2 := by
          rw [mul_comm]
          exact (lt_div_iff₀ hA).mp hnorm
        have hNear := (hOrd i).2.2 j g (hsub hg) |>.1
        change ‖(nativeDivisor (D i) g (j+1))⁻¹ - 1‖ ≤ _ at hNear
        rw [h, inv_zero, zero_sub, norm_neg, norm_one] at hNear
        linarith only [hNear, hsmall]
    have hzero := hZero i w g (ball_subset_ball (by dsimp [d]; simp) hg)
    have hq : packet7C3ComplexDensity (D i) g 0 w = 1 := div_self hCal
    exact nativeSignedRows_of_column_limits (D i) g w hCal hdiv (hq ▸ hzero)
      (hk i w g hg) (hu i w g hg)

end TiltedIsing.Impl.Reference.Packet7R1
